module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.FlatRecognition
public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.Pushforward
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.JoyalOriginalModelStructure
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathObject
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Flat base change and pushforward of categorical fibrations
(Higher Algebra, Proposition B.3.14, Corollary B.3.15, Lemmas B.3.18–B.3.21, Proposition B.4.5)

This module proves:
- Lemma B.3.18 (`isWeaklyContractible_middleSlice_three`): via Quillen's Theorem A, iterated
  undercategories, HTT 2.1.2.5, and Proposition B.3.2 (bypassing Proposition B.3.17).
- Lemmas B.3.19, B.3.20, B.3.21 (`isFlat_comp_surj_stdSimplex`,
  `isWeaklyContractible_middleSlice_stdSimplex`, `isFlat_comp_prod_snd_stdSimplex`).
- Proposition B.3.14 (`categoricalEquivalences_pullback_of_isFlat_of_innerAnodyne`): pullback along
  a flat inner fibration preserves inner anodyne maps as categorical equivalences.
- Corollary B.3.15 (`categoricalEquivalences_pullback_of_isFlat_of_categoricalEquivalence`):
  pullback along a flat categorical fibration over a quasicategory preserves categorical
  equivalences.
- Proposition B.4.5 (`categoricalFibrations_ssetPushforward_of_isFlat`): simplicial pushforward
  along a flat categorical fibration between quasicategories preserves categorical fibrations.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet Opposite
open LeanFormalizations.Quasicategories (leftAnodyneExtensions rightAnodyneExtensions
  leftFibrations rightFibrations IsFinal IsInitial)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen

noncomputable section

/-! ### 1. Basic helpers for slices, fibrations, and face-pullback isomorphisms -/

private theorem innerFibrations_of_isRightFibration {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : IsRightFibration p) : innerFibrations p := by
  intro A B j hj
  rw [innerHornInclusions_eq_iSup] at hj
  simp only [MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k, hk0, _⟩⟩ := hj
  exact hp (n + 1) k hk0

private theorem innerFibrations_of_isLeftFibration {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : IsLeftFibration p) : innerFibrations p := by
  intro A B j hj
  rw [innerHornInclusions_eq_iSup] at hj
  simp only [MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k, _, hkn⟩⟩ := hj
  exact hp (n + 1) k hkn

private theorem isWeaklyContractible_of_isInitial {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} (hx : IsInitial C x) : IsWeaklyContractible C := by
  have hgeom : simplicialGeometricWeakEquivalences (ptMap x) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions
        (ptMap x) hx.leftAnodyneExtensions_point)
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hgeom).1
    (isWeaklyContractible_stdSimplex ⦋0⦌)

/-- An order-preserving map `f : Fin (m + 1) →o Fin (n + 1)` induces a monomorphism
`stdSimplex.map (SimplexCategory.Hom.mk f) : Δ[m] ⟶ Δ[n]` whenever `f` is injective. -/
theorem mono_stdSimplex_map_of_injective {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1))
    (hf : Function.Injective f) :
    Mono (stdSimplex.map (SimplexCategory.Hom.mk f) : (Δ[m] : SSet.{u}) ⟶ Δ[n]) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rcases k with ⟨k⟩
  induction k using SimplexCategory.rec with | _ k =>
  rw [mono_iff_injective]
  intro x y hxy
  apply stdSimplex.ext
  intro j
  exact hf (congrArg (fun z : (Δ[n] : SSet.{u}) _⦋k⦌ ↦ z j) hxy)

/-- Preimage of a face of `Δ[n]` along `p : M ⟶ Δ[n]` equals the full subcategory spanned by
vertices mapping into `T`. -/
private theorem preimage_face_eq_fullSubcategory_stdSimplex {n : ℕ} {M : SSet.{u}} (p : M ⟶ Δ[n])
    (T : Finset (Fin (n + 1))) :
    (stdSimplex.face T).preimage p =
      fullSubcategory M (fun x ↦
        stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) ∈ T) := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m =>
  change p.app (op ⦋m⦌) x ∈ (stdSimplex.face T).obj (op ⦋m⦌) ↔
    x ∈ (fullSubcategory M _).obj (op ⦋m⦌)
  rw [stdSimplex.mem_face_iff, mem_fullSubcategory_obj]
  constructor
  · intro h φ
    have hφ : φ = SimplexCategory.const ⦋0⦌ ⦋m⦌ (φ.toOrderHom 0) := by
      ext a : 3; fin_cases a; rfl
    have hj : p.app (op ⦋0⦌) (M.map φ.op x) =
        (Δ[n] : SSet.{u}).map φ.op (p.app (op ⦋m⦌) x) := sset_nat_apply p φ.op x
    change stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv
      (HomotopyCategory.objEquiv.symm (M.map φ.op x)))) ∈ T
    rw [Equiv.apply_symm_apply, hj, hφ]
    exact h (φ.toOrderHom 0)
  · intro h j
    have hj := h (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)
    change stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) (HomotopyCategory.objEquiv
      (HomotopyCategory.objEquiv.symm (M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x)))) ∈ T at hj
    rw [Equiv.apply_symm_apply, sset_nat_apply p (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x] at hj
    exact hj

theorem yonedaEquiv_const_comp_stdSimplex {r n : ℕ}
    (g : (Δ[r] : SSet.{u}) ⟶ Δ[n]) (t : Fin (r + 1)) :
    stdSimplex.obj₀Equiv (SSet.yonedaEquiv
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ t) ≫ g)) =
      (SSet.yonedaEquiv g) t := by
  rw [← SSet.yonedaEquiv_naturality]
  rfl

theorem stdSimplex_hom_app_apply {a b r : ℕ} (h : (Δ[a] : SSet.{u}) ⟶ Δ[b])
    (s : (Δ[a] : SSet.{u}) _⦋r⦌) (t : Fin (r + 1)) :
    (h.app (op ⦋r⦌) s) t = (SSet.yonedaEquiv h) (s t) := by
  have h1 := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q))
    (show stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ t) ≫ (SSet.yonedaEquiv.symm s ≫ h) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (s t)) ≫ h by
      rw [← Category.assoc]; congr 1)
  rw [yonedaEquiv_const_comp_stdSimplex, yonedaEquiv_const_comp_stdSimplex,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

/-- Every standard simplex `Δ[n]` is a quasicategory. -/
theorem stdSimplex_quasicategory (n : ℕ) : (Δ[n] : SSet.{u}).Quasicategory := by
  constructor
  intro r t f ht0 htr
  -- Extract the vertices of `f : Λ[r+2, t] ⟶ Δ[n]`.
  have hmem_v : ∀ j : Fin (r + 3),
      (stdSimplex.obj₀Equiv.symm j : (Δ[r + 2] : SSet.{u}) _⦋0⦌) ∈ (horn (r + 2) t).obj (op ⦋0⦌) := by
    intro j
    rw [mem_horn_iff_notMem_range]
    have hex : ∃ l : Fin (r + 3), l ≠ t ∧ l ≠ j := by
      by_cases h0 : (0 : Fin (r + 3)) ≠ j
      · exact ⟨0, Fin.ne_of_lt ht0, h0⟩
      · by_cases hl : Fin.last (r + 2) ≠ j
        · exact ⟨Fin.last (r + 2), Fin.ne_of_gt htr, hl⟩
        · push Not at h0 hl
          exact absurd (h0.trans hl.symm) (by intro h; have := congrArg Fin.val h; omega)
    obtain ⟨l, hlt, hlj⟩ := hex
    refine ⟨l, hlt, ?_⟩
    rintro ⟨a, ha⟩
    exact hlj (by simpa [stdSimplex.obj₀Equiv, stdSimplex.const] using ha.symm)
  let v : Fin (r + 3) → Fin (n + 1) := fun j ↦
    stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hmem_v j⟩)
  have hv_step : ∀ k : ℕ, (hk : k + 1 < r + 3) → v ⟨k, by omega⟩ ≤ v ⟨k + 1, hk⟩ := by
    intro k hk
    let eFun : Fin 2 →o Fin (r + 3) :=
      ⟨fun a ↦ if a = 0 then ⟨k, by omega⟩ else ⟨k + 1, hk⟩, fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all⟩
    let eHom : ⦋1⦌ ⟶ ⦋r + 2⦌ := SimplexCategory.Hom.mk eFun
    let e : (Δ[r + 2] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm eHom
    have he_mem : e ∈ (horn (r + 2) t).obj (op ⦋1⦌) := by
      rw [mem_horn_iff_notMem_range]
      by_cases hk0 : k = 0
      · refine ⟨Fin.last (r + 2), Fin.ne_of_gt htr, ?_⟩
        rintro ⟨a, ha⟩
        fin_cases a
        · have hval : k = r + 2 := congrArg Fin.val ha; omega
        · have hval : k + 1 = r + 2 := congrArg Fin.val ha; omega
      · refine ⟨0, Fin.ne_of_lt ht0, ?_⟩
        rintro ⟨a, ha⟩
        fin_cases a
        · have hval : k = 0 := congrArg Fin.val ha; omega
        · have hval : k + 1 = 0 := congrArg Fin.val ha; omega
    have hmon := (stdSimplex.objEquiv (f.app (op ⦋1⦌) ⟨e, he_mem⟩)).toOrderHom.monotone
      (by decide : (0 : Fin 2) ≤ 1)
    have h0 : (f.app (op ⦋1⦌) ⟨e, he_mem⟩) 0 = v ⟨k, by omega⟩ := by
      have hnat := sset_nat_apply f (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ⟨e, he_mem⟩
      have hsrc : (horn (r + 2) t : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ⟨e, he_mem⟩ =
          ⟨stdSimplex.obj₀Equiv.symm ⟨k, by omega⟩, hmem_v ⟨k, by omega⟩⟩ := by
        apply Subtype.ext; apply stdSimplex.ext; intro a; fin_cases a; rfl
      rw [hsrc] at hnat
      exact (congrArg stdSimplex.obj₀Equiv hnat).symm
    have h1 : (f.app (op ⦋1⦌) ⟨e, he_mem⟩) 1 = v ⟨k + 1, hk⟩ := by
      have hnat := sset_nat_apply f (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ⟨e, he_mem⟩
      have hsrc : (horn (r + 2) t : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ⟨e, he_mem⟩ =
          ⟨stdSimplex.obj₀Equiv.symm ⟨k + 1, hk⟩, hmem_v ⟨k + 1, hk⟩⟩ := by
        apply Subtype.ext; apply stdSimplex.ext; intro a; fin_cases a; rfl
      rw [hsrc] at hnat
      exact (congrArg stdSimplex.obj₀Equiv hnat).symm
    simpa [h0, h1] using hmon
  have hv_mon : Monotone v := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.1 hab)
    have haux : ∀ m : ℕ, ∀ (h : a.val + m < r + 3), v a ≤ v ⟨a.val + m, h⟩ := by
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro h
        exact le_trans (ih (by omega)) (hv_step (a.val + m) h)
    have hle := haux d (by omega)
    have heq : (⟨a.val + d, by omega⟩ : Fin (r + 3)) = b := Fin.ext hd.symm
    rw [heq] at hle
    exact hle
  refine ⟨stdSimplex.map (SimplexCategory.Hom.mk ⟨v, hv_mon⟩), ?_⟩
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m =>
  apply stdSimplex.ext
  intro j
  have hnat := sset_nat_apply f (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x
  have hsrc : (horn (r + 2) t : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x =
      ⟨stdSimplex.obj₀Equiv.symm (x.1 j), hmem_v (x.1 j)⟩ := by
    apply Subtype.ext; apply stdSimplex.ext; intro a; fin_cases a; rfl
  rw [hsrc] at hnat
  exact (congrArg stdSimplex.obj₀Equiv hnat).symm

/-- The inclusion of the preimage of a face of `Δ[n]` along any map `q : C ⟶ Δ[n]` is an inner fibration. -/
theorem innerFibrations_preimage_face_ι {n : ℕ} {C : SSet.{u}} (q : C ⟶ Δ[n])
    (S : Finset (Fin (n + 1))) : innerFibrations ((stdSimplex.face S).preimage q).ι := by
  intro X Y j hj
  rw [innerHornInclusions_eq_iSup] at hj
  simp only [MorphismProperty.iSup_iff] at hj
  obtain ⟨r, ⟨k, hk0, hkr⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  have hfull : SSet.yonedaEquiv v ∈ ((stdSimplex.face S).preimage q).obj (op ⦋r + 2⦌) := by
    change q.app (op ⦋r + 2⦌) (SSet.yonedaEquiv v) ∈ (stdSimplex.face S).obj (op ⦋r + 2⦌)
    rw [stdSimplex.mem_face_iff]
    intro a
    have hmem : (stdSimplex.obj₀Equiv.symm a : (Δ[r + 2] : SSet.{u}) _⦋0⦌) ∈
        (horn (r + 2) k).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      have hex : ∃ l : Fin (r + 3), l ≠ k ∧ l ≠ a := by
        by_cases h0 : (0 : Fin (r + 3)) ≠ a
        · exact ⟨0, Fin.ne_of_lt hk0, h0⟩
        · by_cases hl : Fin.last (r + 2) ≠ a
          · exact ⟨Fin.last (r + 2), Fin.ne_of_gt hkr, hl⟩
          · push Not at h0 hl
            exact absurd (h0.trans hl.symm) (by intro h; have := congrArg Fin.val h; omega)
      obtain ⟨l, hlk, hla⟩ := hex
      refine ⟨l, hlk, ?_⟩
      rintro ⟨t, ht⟩
      exact hla (by simpa [stdSimplex.obj₀Equiv, stdSimplex.const] using ht.symm)
    have hpt : (q.app (op ⦋r + 2⦌) (SSet.yonedaEquiv v)) a =
        stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a))) := by
      have h1 := sset_nat_apply (v ≫ q) (SimplexCategory.const ⦋0⦌ ⦋r + 2⦌ a).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋r + 2⦌))
      have h2 : (Δ[r + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋r + 2⦌ a).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋r + 2⦌)) = stdSimplex.obj₀Equiv.symm a := by
        apply stdSimplex.ext; intro t; fin_cases t; rfl
      rw [h2] at h1
      have h3 := congrArg stdSimplex.obj₀Equiv h1
      exact h3.symm
    rw [hpt]
    have hsq := congrArg (fun f : (horn (r + 2) k : SSet.{u}) ⟶ C ↦
      f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm a, hmem⟩) sq.w
    change (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm a, hmem⟩).1 =
      v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) at hsq
    rw [← hsq]
    have hmem_u : q.app (op ⦋0⦌) (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm a, hmem⟩).1 ∈
        (stdSimplex.face S).obj (op ⦋0⦌) :=
      (u.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm a, hmem⟩).2
    rw [stdSimplex.mem_face_iff] at hmem_u
    exact hmem_u 0
  let vLift : ((stdSimplex.face S).preimage q : SSet.{u}) _⦋r + 2⦌ := ⟨SSet.yonedaEquiv v, hfull⟩
  refine ⟨⟨SSet.yonedaEquiv.symm vLift, ?_, ?_⟩⟩
  · apply (cancel_mono ((stdSimplex.face S).preimage q).ι).1
    rw [Category.assoc]
    have hright : SSet.yonedaEquiv.symm vLift ≫
        ((stdSimplex.face S).preimage q).ι = v := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hright, sq.w]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl

/-- Pulling back a flat inner fibration `p : M ⟶ Δ[n]` along an injective simplex map
`φ : Δ[m] ⟶ Δ[n]` gives an isomorphism on middle slice fibers over any subset `S ⊆ Fin (m + 1)`
when the endpoints `a` and `E` lie over `φ(0)` and `φ(m)`. -/
theorem middleSlice_preimage_iso_of_mono_simplex {m n : ℕ}
    {M : SSet.{u}} (p : M ⟶ Δ[n])
    (f : Fin (m + 1) →o Fin (n + 1)) (hf : Function.Injective f)
    (E : M _⦋0⦌) (hE : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E) = f (Fin.last m))
    (a : (simplicialOvercategory (ptMap E)) _⦋0⦌)
    (ha : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a) = f 0)
    (S : Finset (Fin (m + 1))) :
    let φ : (Δ[m] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.Hom.mk f)
    let Mφ := pullback p φ
    let pφ : Mφ ⟶ Δ[m] := pullback.snd p φ
    let Eφ : Mφ _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (ptMap E)
      (ptMap (stdSimplex.obj₀Equiv.symm (Fin.last m))) (by
        dsimp only [ptMap]
        rw [SSet.const_comp, SSet.const_comp]
        congr 1
        apply stdSimplex.obj₀Equiv.injective
        exact hE))
    have _hEφ_fst : (pullback.fst p φ).app (op ⦋0⦌) Eφ = E := by
      have := SSet.yonedaEquiv_comp (pullback.lift (ptMap E)
        (ptMap (stdSimplex.obj₀Equiv.symm (Fin.last m))) (by
          dsimp only [ptMap]; rw [SSet.const_comp, SSet.const_comp]
          congr 1; apply stdSimplex.obj₀Equiv.injective; exact hE)) (pullback.fst p φ)
      rw [pullback.lift_fst, yonedaEquiv_const_eq] at this; exact this.symm
    let p₂ : simplicialUndercategory (ptMap a) ⟶ Δ[n] :=
      simplicialUndercategoryProjection (ptMap a) ≫ simplicialOvercategoryProjection (ptMap E) ≫ p
    ∃ (aφ : (simplicialOvercategory (ptMap Eφ)) _⦋0⦌),
      stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ).app (op ⦋0⦌) aφ) = 0 ∧
      stdSimplex.obj₀Equiv (pφ.app (op ⦋0⦌) Eφ) = Fin.last m ∧
      Nonempty (((stdSimplex.face (S.image f)).preimage p₂ : SSet.{u}) ≅
        ((stdSimplex.face S).preimage
          (simplicialUndercategoryProjection (ptMap aφ) ≫
            simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ) : SSet.{u})) := by
  intro φ Mφ pφ Eφ hEφ_fst p₂
  have hmono_φ : Mono φ := mono_stdSimplex_map_of_injective f hf
  have hmono_q : Mono (pullback.fst p φ) := pullback.fst_of_mono
  have hEφ_snd : stdSimplex.obj₀Equiv (pφ.app (op ⦋0⦌) Eφ) = Fin.last m := by
    have := SSet.yonedaEquiv_comp (pullback.lift (ptMap E)
      (ptMap (stdSimplex.obj₀Equiv.symm (Fin.last m))) (by
        dsimp only [ptMap]; rw [SSet.const_comp, SSet.const_comp]
        congr 1; apply stdSimplex.obj₀Equiv.injective; exact hE)) pφ
    rw [pullback.lift_snd, yonedaEquiv_const_eq] at this
    rw [← this]; exact Equiv.apply_symm_apply _ _
  -- Helper: any map `g : Δ[k] ⟶ Δ[n]` whose vertices lie in `Set.range f` factors through `φ`.
  have hfactor_simplex : ∀ {k : ℕ} (g : (Δ[k] : SSet.{u}) ⟶ Δ[n]),
      (∀ j : Fin (k + 1), ((SSet.yonedaEquiv g) j) ∈ Set.range f) →
      ∃ g' : (Δ[k] : SSet.{u}) ⟶ Δ[m], g' ≫ φ = g := by
    intro k g hg
    choose val hval using hg
    let homF : Fin (k + 1) →o Fin (m + 1) :=
      ⟨val, fun i j hij ↦ by
        by_contra hlt
        have hlt' : val j < val i := lt_of_not_ge hlt
        have h1 : f (val j) < f (val i) := lt_of_le_of_ne (f.monotone (le_of_lt hlt'))
          (fun heq ↦ ne_of_lt hlt' (hf heq))
        have h2 : (SSet.yonedaEquiv g) i ≤ (SSet.yonedaEquiv g) j :=
          (stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom.monotone hij
        rw [← hval i, ← hval j] at h2
        exact not_lt_of_ge h2 h1⟩
    refine ⟨stdSimplex.map (SimplexCategory.Hom.mk homF), ?_⟩
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    change f (val j) = (SSet.yonedaEquiv g) j
    exact hval j
  -- Lift `a` to `aφ : (simplicialOvercategory (ptMap Eφ)) _⦋0⦌`.
  let fa : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M :=
    (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] (ptMap a)).val
  have hfa_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ fa =
      ptMap ((simplicialOvercategoryProjection (ptMap E)).app (op ⦋0⦌) a) :=
    (simplicialOvercategoryProjection_homEquiv (ptMap E) (ptMap a)).symm.trans (SSet.const_comp a _)
  have hfa_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ fa = ptMap E :=
    (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] (ptMap a)).2
  let edge_a : (Δ[1] : SSet.{u}) ⟶ M := (simplicialJoinStdIso 0 0).inv ≫ fa
  have hedge_a_0 : (SSet.yonedaEquiv (edge_a ≫ p)) (0 : Fin 2) = f 0 := by
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ edge_a ≫ p =
        ptMap (p.app (op ⦋0⦌) ((simplicialOvercategoryProjection (ptMap E)).app (op ⦋0⦌) a)) := by
      dsimp only [edge_a]
      rw [← Category.assoc, ← Category.assoc]
      have h1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          (simplicialJoinStdIso 0 0).inv = simplicialJoinInl Δ[0] Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
      rw [h1, hfa_inl, SSet.const_comp]
    have h2 := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv k)) hδ
    rw [yonedaEquiv_const_eq] at h2
    have h0_eq : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ edge_a ≫ p)) =
        (SSet.yonedaEquiv (edge_a ≫ p)) (0 : Fin 2) := by
      change stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ edge_a ≫ p)) = _
      rw [← SSet.yonedaEquiv_naturality]; rfl
    rw [← h0_eq]; exact h2.trans ha
  have hedge_a_1 : (SSet.yonedaEquiv (edge_a ≫ p)) (1 : Fin 2) = f (Fin.last m) := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ edge_a ≫ p = ptMap (p.app (op ⦋0⦌) E) := by
      dsimp only [edge_a]
      rw [← Category.assoc, ← Category.assoc]
      have h0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          (simplicialJoinStdIso 0 0).inv = simplicialJoinInr Δ[0] Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
      rw [h0, hfa_inr, SSet.const_comp]
    have h2 := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv k)) hδ
    rw [yonedaEquiv_const_eq] at h2
    have h1_eq : stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edge_a ≫ p)) =
        (SSet.yonedaEquiv (edge_a ≫ p)) (1 : Fin 2) := by
      change stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ edge_a ≫ p)) = _
      rw [← SSet.yonedaEquiv_naturality]; rfl
    rw [← h1_eq]; exact h2.trans hE
  obtain ⟨ga', hga'⟩ := hfactor_simplex (edge_a ≫ p) (fun j ↦ by
    fin_cases j
    · exact ⟨0, hedge_a_0.symm⟩
    · exact ⟨Fin.last m, hedge_a_1.symm⟩)
  let faφ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Mφ :=
    pullback.lift fa ((simplicialJoinStdIso 0 0).hom ≫ ga') (by
      rw [Category.assoc, hga']
      dsimp only [edge_a]
      rw [← Category.assoc, Iso.hom_inv_id_assoc])
  have hfaφ_fst : faφ ≫ pullback.fst p φ = fa := pullback.lift_fst _ _ _
  have hfaφ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ faφ = ptMap Eφ := by
    apply (cancel_mono (pullback.fst p φ)).1
    rw [Category.assoc, hfaφ_fst, hfa_inr, SSet.const_comp, hEφ_fst]
  let aφHom : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (ptMap Eφ) :=
    (simplicialOvercategoryHomEquiv (ptMap Eφ) Δ[0]).symm ⟨faφ, hfaφ_inr⟩
  let aφ : (simplicialOvercategory (ptMap Eφ)) _⦋0⦌ := SSet.yonedaEquiv aφHom
  have haφ_const : ptMap aφ = aφHom :=
    SSet.yonedaEquiv.injective (yonedaEquiv_const_eq aφ)
  have haφ_0 : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ).app (op ⦋0⦌) aφ) = 0 := by
    apply hf
    have hcomp : aφHom ≫ simplicialOvercategoryProjection (ptMap Eφ) ≫ pullback.fst p φ =
        ptMap ((simplicialOvercategoryProjection (ptMap E)).app (op ⦋0⦌) a) := by
      rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv, Category.assoc]
      dsimp only [aφHom]; rw [Equiv.apply_symm_apply, hfaφ_fst, hfa_inl]
    have h1 : (ptMap aφ ≫ simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ) ≫ φ =
        ptMap (p.app (op ⦋0⦌) ((simplicialOvercategoryProjection (ptMap E)).app (op ⦋0⦌) a)) := by
      rw [haφ_const, Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc,
        ← Category.assoc, Category.assoc aφHom, hcomp, SSet.const_comp]
    have h2 := congrArg (fun k ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv k)) h1
    rw [yonedaEquiv_const_eq] at h2
    have hL : stdSimplex.obj₀Equiv (SSet.yonedaEquiv ((ptMap aφ ≫
        simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ) ≫ φ)) =
        f (stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ).app (op ⦋0⦌) aφ)) := by
      rw [SSet.const_comp, SSet.const_comp, yonedaEquiv_const_eq]; rfl
    rw [← hL]; exact h2.trans ha
  refine ⟨aφ, haφ_0, hEφ_snd, ⟨?_⟩⟩
  -- Build the forward map `ψ : ((stdSimplex.face S).preimage p₂φ) ⟶ ((stdSimplex.face (S.image f)).preimage p₂)`
  -- induced by `pullback.fst p φ`, and prove it is an isomorphism on each `⦋k⦌`.
  let p₂φ : simplicialUndercategory (ptMap aφ) ⟶ Δ[m] :=
    simplicialUndercategoryProjection (ptMap aφ) ≫ simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ
  let q_ov : simplicialOvercategory (ptMap Eφ) ⟶ simplicialOvercategory (ptMap E) :=
    simplicialOvercategoryChange (ptMap Eφ) (𝟙 Δ[0]) (pullback.fst p φ)
      (by rw [Category.id_comp, SSet.const_comp, hEφ_fst])
  have hq_ov_a : ptMap aφ ≫ q_ov = ptMap a := by
    apply (simplicialOvercategoryHomEquiv (ptMap E) Δ[0]).injective
    apply Subtype.ext
    rw [haφ_const, simplicialOvercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [aφHom]; rw [Equiv.apply_symm_apply]
    exact hfaφ_fst
  let q_un : simplicialUndercategory (ptMap aφ) ⟶ simplicialUndercategory (ptMap a) :=
    simplicialUndercategoryChange (ptMap aφ) (𝟙 Δ[0]) q_ov
      (by rw [Category.id_comp, hq_ov_a])
  have hq_un_p : q_un ≫ p₂ = p₂φ ≫ φ := by
    dsimp only [p₂, p₂φ, q_un, q_ov]
    rw [← Category.assoc, simplicialUndercategoryChange_projection, Category.assoc,
      ← Category.assoc (simplicialOvercategoryChange _ _ _ _),
      simplicialOvercategoryChange_projection, Category.assoc, pullback.condition]
    rfl
  have hq_un_mono : Mono q_un := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    intro x y hxy
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialUndercategoryHomEquiv (ptMap aφ) Δ[k.unop.len]).injective
    apply Subtype.ext
    apply (simplicialOvercategoryHomEquiv (ptMap Eφ) (simplicialJoin Δ[0] Δ[k.unop.len])).injective
    apply Subtype.ext
    apply (cancel_mono (pullback.fst p φ)).1
    have hcomp_eq : SSet.yonedaEquiv.symm x ≫ q_un = SSet.yonedaEquiv.symm y ≫ q_un := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hxy]
    have h1 := congrArg (fun t ↦ (simplicialUndercategoryHomEquiv (ptMap a) Δ[k.unop.len] t).val) hcomp_eq
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change] at h1
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h1
    have h2 := congrArg (fun t ↦ (simplicialOvercategoryHomEquiv (ptMap E) _ t).val) h1
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_change] at h2
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h2
    exact h2
  let ψ : ((stdSimplex.face S).preimage p₂φ : SSet.{u}) ⟶
      ((stdSimplex.face (S.image f)).preimage p₂ : SSet.{u}) :=
    ((stdSimplex.face (S.image f)).preimage p₂).lift
      (((stdSimplex.face S).preimage p₂φ).ι ≫ q_un) (by
        rintro ⟨k⟩ _ ⟨x, rfl⟩
        induction k using SimplexCategory.rec with | _ k =>
        change (q_un ≫ p₂).app (op ⦋k⦌) x.1 ∈ (stdSimplex.face (S.image f)).obj (op ⦋k⦌)
        rw [hq_un_p]
        have hx : p₂φ.app (op ⦋k⦌) x.1 ∈ (stdSimplex.face S).obj (op ⦋k⦌) := x.2
        rw [stdSimplex.mem_face_iff] at hx ⊢
        intro j
        exact Finset.mem_image_of_mem f (hx j))
  have hψ_iso : IsIso ψ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro k
    rcases k with ⟨k⟩
    induction k using SimplexCategory.rec with | _ k =>
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · apply Subtype.ext
      have h1 : q_un.app (op ⦋k⦌) x.1 = q_un.app (op ⦋k⦌) y.1 := congrArg Subtype.val hxy
      exact ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app q_un).1 hq_un_mono (op ⦋k⦌))) h1
    · -- Lift `y.1 : (simplicialUndercategory (ptMap a)) _⦋k⦌` along `q_un` using `hfactor_simplex`.
      let g_un : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ simplicialOvercategory (ptMap E) :=
        (simplicialUndercategoryHomEquiv (ptMap a) Δ[k] (SSet.yonedaEquiv.symm y.1)).val
      have hg_un_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ g_un = ptMap a :=
        (simplicialUndercategoryHomEquiv (ptMap a) Δ[k] (SSet.yonedaEquiv.symm y.1)).2
      let g_ov : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ M :=
        (simplicialOvercategoryHomEquiv (ptMap E) (simplicialJoin Δ[0] Δ[k]) g_un).val
      have hg_ov_inr : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≫ g_ov =
          ptMap E :=
        (simplicialOvercategoryHomEquiv (ptMap E) (simplicialJoin Δ[0] Δ[k]) g_un).2
      let isoJ : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
          (Δ[0 + k + 1 + 0 + 1] : SSet.{u}) :=
        (simplicialJoinBifunctor.mapIso (CategoryTheory.Iso.prod (simplicialJoinStdIso 0 k) (Iso.refl Δ[0]))) ≪≫
          simplicialJoinStdIso (0 + k + 1) 0
      let simplexM : (Δ[0 + k + 1 + 0 + 1] : SSet.{u}) ⟶ M := isoJ.inv ≫ g_ov
      -- Every vertex of `simplexM ≫ p` lies in `Set.range f`:
      -- vertex `0` is `f 0`, vertices `1..k+1` lie in `S.image f`, vertex `k+2` is `f (Fin.last m)`.
      have hverts : ∀ j : Fin (0 + k + 1 + 0 + 1 + 1), (SSet.yonedaEquiv (simplexM ≫ p)) j ∈ Set.range f := by
        intro j
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨0, ?_⟩
          have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ 0) ≫ isoJ.inv =
              simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫
                simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0] := by
            dsimp only [isoJ]
            rw [Iso.comp_inv_eq]
            dsimp only [Iso.trans_hom, Functor.mapIso_hom]
            have hL : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
                simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 k).prod (Iso.refl Δ[0])).hom =
                (simplicialJoinStdIso 0 k).hom ≫ simplicialJoinInl Δ[0 + k + 1] Δ[0] :=
              simplicialJoinInl_naturality (simplicialJoinStdIso 0 k).hom (𝟙 Δ[0])
            rw [Category.assoc, ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]),
              hL, Category.assoc, ← Category.assoc (simplicialJoinInl Δ[0] Δ[k]),
              simplicialJoinStdIso_inl, simplicialJoinStdIso_inl,
              ← stdSimplex.map_comp]
            exact congrArg stdSimplex.map (by
              ext i : 3; fin_cases i; apply Fin.ext
              simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
                AugmentedSimplexCategory.inl'_eval]; rfl)
          have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ 0) ≫ simplexM ≫ p =
              ptMap (p.app (op ⦋0⦌) ((simplicialOvercategoryProjection (ptMap E)).app (op ⦋0⦌) a)) := by
            dsimp only [simplexM]
            have hproj_ov : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) Δ[0] ≫ g_ov =
                g_un ≫ simplicialOvercategoryProjection (ptMap E) :=
              (simplicialOvercategoryProjection_homEquiv (ptMap E) g_un).symm
            rw [← Category.assoc, ← Category.assoc, h0, Category.assoc, Category.assoc,
              ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]) g_ov,
              hproj_ov, ← Category.assoc, ← Category.assoc (simplicialJoinInl Δ[0] Δ[k]) g_un,
              hg_un_inl, Category.assoc, SSet.const_comp]; rfl
          have h3 := congrArg (fun t ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv t)) hval
          rw [yonedaEquiv_const_eq, yonedaEquiv_const_comp_stdSimplex] at h3
          exact ha.symm.trans h3.symm
        · by_cases hjl : j = Fin.last (0 + k + 1 + 0 + 1)
          · subst hjl
            refine ⟨Fin.last m, ?_⟩
            have hlast : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌
                (Fin.last (0 + k + 1 + 0 + 1))) ≫ isoJ.inv =
                simplicialJoinInr (simplicialJoin Δ[0] Δ[k]) Δ[0] := by
              dsimp only [isoJ]
              rw [Iso.comp_inv_eq]
              dsimp only [Iso.trans_hom, Functor.mapIso_hom]
              have hR : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
                  simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 k).prod (Iso.refl Δ[0])).hom =
                  𝟙 Δ[0] ≫ simplicialJoinInr Δ[0 + k + 1] Δ[0] :=
                simplicialJoinInr_naturality (simplicialJoinStdIso 0 k).hom (𝟙 Δ[0])
              rw [← Category.assoc (simplicialJoinInr _ Δ[0]), hR, Category.id_comp, simplicialJoinStdIso_inr]
              exact congrArg stdSimplex.map (by
                ext i : 3; fin_cases i
                rw [AugmentedSimplexCategory.inr'_eval]; rfl)
            have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌
                (Fin.last (0 + k + 1 + 0 + 1))) ≫ simplexM ≫ p =
                ptMap (p.app (op ⦋0⦌) E) := by
              dsimp only [simplexM]
              rw [← Category.assoc, ← Category.assoc, hlast, hg_ov_inr, SSet.const_comp]
            have h3 := congrArg (fun t ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv t)) hval
            rw [yonedaEquiv_const_eq, yonedaEquiv_const_comp_stdSimplex] at h3
            exact hE.symm.trans h3.symm
          · -- Middle vertex `j` with `1 ≤ j.val ≤ k + 1`.
            have hj_gt : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
            have hj_lt : j.val < 0 + k + 1 + 0 + 1 :=
              lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h ↦ hjl (Fin.ext h))
            let t : Fin (k + 1) := ⟨j.val - 1, by omega⟩
            have hmid : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ j) ≫ isoJ.inv =
                stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ t) ≫
                  simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫
                    simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0] := by
              dsimp only [isoJ]
              rw [Iso.comp_inv_eq]
              dsimp only [Iso.trans_hom, Functor.mapIso_hom]
              have hL : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
                  simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 k).prod (Iso.refl Δ[0])).hom =
                  (simplicialJoinStdIso 0 k).hom ≫ simplicialJoinInl Δ[0 + k + 1] Δ[0] :=
                simplicialJoinInl_naturality (simplicialJoinStdIso 0 k).hom (𝟙 Δ[0])
              rw [Category.assoc, Category.assoc,
                ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]),
                hL, Category.assoc, ← Category.assoc (simplicialJoinInr Δ[0] Δ[k]),
                simplicialJoinStdIso_inr, simplicialJoinStdIso_inl,
                ← stdSimplex.map_comp, ← stdSimplex.map_comp]
              exact congrArg stdSimplex.map (by
                ext i : 3; fin_cases i; apply Fin.ext
                simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
                  AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval]
                change j.val = (0 + 1) + (j.val - 1); omega)
            have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1 + 0 + 1⦌ j) ≫ simplexM ≫ p =
                stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ t) ≫ SSet.yonedaEquiv.symm y.1 ≫ p₂ := by
              dsimp only [simplexM, p₂]
              have hproj_ov : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) Δ[0] ≫ g_ov =
                  g_un ≫ simplicialOvercategoryProjection (ptMap E) :=
                (simplicialOvercategoryProjection_homEquiv (ptMap E) g_un).symm
              have hproj_un : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ g_un =
                  SSet.yonedaEquiv.symm y.1 ≫ simplicialUndercategoryProjection (ptMap a) :=
                (simplicialUndercategoryProjection_homEquiv (ptMap a) (SSet.yonedaEquiv.symm y.1)).symm
              rw [← Category.assoc, ← Category.assoc, hmid, Category.assoc, Category.assoc,
                Category.assoc,
                ← Category.assoc (simplicialJoinInl (simplicialJoin Δ[0] Δ[k]) Δ[0]) g_ov,
                hproj_ov, ← Category.assoc (simplicialJoinInr Δ[0] Δ[k]) (g_un ≫ _),
                ← Category.assoc (simplicialJoinInr Δ[0] Δ[k]) g_un, hproj_un,
                Category.assoc, Category.assoc]
            have h3 := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv u)) hval
            rw [yonedaEquiv_const_comp_stdSimplex, yonedaEquiv_const_comp_stdSimplex] at h3
            have hy_mem : p₂.app (op ⦋k⦌) y.1 ∈ (stdSimplex.face (S.image f)).obj (op ⦋k⦌) := y.2
            rw [stdSimplex.mem_face_iff] at hy_mem
            have ht_mem := Finset.mem_image.1 (hy_mem t)
            obtain ⟨s, _, hs⟩ := ht_mem
            refine ⟨s, hs.trans ?_⟩
            have hR : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm y.1 ≫ p₂)) t = (p₂.app (op ⦋k⦌) y.1) t := by
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            rw [← hR, ← h3]
      obtain ⟨gM', hgM'⟩ := hfactor_simplex (simplexM ≫ p) hverts
      let g_ovφ : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ Mφ :=
        pullback.lift g_ov (isoJ.hom ≫ gM') (by
          rw [Category.assoc, hgM']; dsimp only [simplexM]; rw [← Category.assoc, Iso.hom_inv_id_assoc])
      have hg_ovφ_fst : g_ovφ ≫ pullback.fst p φ = g_ov := pullback.lift_fst _ _ _
      have hg_ovφ_inr : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
          g_ovφ = ptMap Eφ := by
        apply (cancel_mono (pullback.fst p φ)).1
        rw [Category.assoc, hg_ovφ_fst, hg_ov_inr, SSet.const_comp, hEφ_fst]
      let g_unφ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ simplicialOvercategory (ptMap Eφ) :=
        (simplicialOvercategoryHomEquiv (ptMap Eφ) (simplicialJoin Δ[0] Δ[k])).symm ⟨g_ovφ, hg_ovφ_inr⟩
      have hg_unφ_q : g_unφ ≫ q_ov = g_un := by
        apply (simplicialOvercategoryHomEquiv (ptMap E) _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_change]
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        dsimp only [g_unφ]; rw [Equiv.apply_symm_apply]; exact hg_ovφ_fst
      have hg_unφ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ g_unφ = ptMap aφ := by
        apply (simplicialOvercategoryHomEquiv (ptMap Eφ) Δ[0]).injective
        apply Subtype.ext
        apply (cancel_mono (pullback.fst p φ)).1
        have h1 : (simplicialOvercategoryHomEquiv (ptMap Eφ) Δ[0]
            (simplicialJoinInl Δ[0] Δ[k] ≫ g_unφ)).val ≫ pullback.fst p φ =
            (simplicialOvercategoryHomEquiv (ptMap E) Δ[0] (simplicialJoinInl Δ[0] Δ[k] ≫ g_un)).val := by
          rw [← hg_unφ_q, ← Category.assoc, simplicialOvercategoryHomEquiv_change]
          simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        rw [h1, hg_un_inl, haφ_const]
        dsimp only [aφHom]; rw [Equiv.apply_symm_apply, hfaφ_fst]
      let xHom : (Δ[k] : SSet.{u}) ⟶ simplicialUndercategory (ptMap aφ) :=
        (simplicialUndercategoryHomEquiv (ptMap aφ) Δ[k]).symm ⟨g_unφ, hg_unφ_inl⟩
      have hxHom_q : xHom ≫ q_un = SSet.yonedaEquiv.symm y.1 := by
        apply (simplicialUndercategoryHomEquiv (ptMap a) Δ[k]).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change]
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        dsimp only [xHom]; rw [Equiv.apply_symm_apply]; exact hg_unφ_q
      let x : (simplicialUndercategory (ptMap aφ)) _⦋k⦌ := SSet.yonedaEquiv xHom
      have hx_q : q_un.app (op ⦋k⦌) x = y.1 := by
        have := congrArg SSet.yonedaEquiv hxHom_q
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
        exact this
      have hx_mem : p₂φ.app (op ⦋k⦌) x ∈ (stdSimplex.face S).obj (op ⦋k⦌) := by
        rw [stdSimplex.mem_face_iff]
        intro j
        have hy_mem : p₂.app (op ⦋k⦌) y.1 ∈ (stdSimplex.face (S.image f)).obj (op ⦋k⦌) := y.2
        rw [stdSimplex.mem_face_iff] at hy_mem
        have hEq : φ.app (op ⦋k⦌) (p₂φ.app (op ⦋k⦌) x) = p₂.app (op ⦋k⦌) y.1 := by
          rw [← hx_q]
          exact (ConcreteCategory.congr_hom (congr_app hq_un_p (op ⦋k⦌)) x).symm
        have hj := hy_mem j
        rw [← hEq] at hj
        obtain ⟨s, hsS, hfs⟩ := Finset.mem_image.1 hj
        have : s = (p₂φ.app (op ⦋k⦌) x) j := hf hfs
        rwa [← this]
      exact ⟨⟨x, hx_mem⟩, Subtype.ext hx_q⟩
  exact (asIso ψ).symm

/-- Specialized single-vertex version of `middleSlice_preimage_iso_of_mono_simplex`:
for a flat inner fibration `p : M ⟶ Δ[n]` and three vertices `i < k < j` of `Δ[n]`,
the fiber `((M_{/E})_{a/}) ×_{Δ[n]} {k}` is weakly contractible. -/
theorem isWeaklyContractible_middleSlice_single_of_isFlat {n : ℕ}
    {M : SSet.{u}} (p : M ⟶ Δ[n]) (hp : innerFibrations p) (hflat : IsFlat p)
    {i k j : Fin (n + 1)} (hik : i < k) (hkj : k < j)
    (E : M _⦋0⦌) (hE : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E) = j)
    (a : (simplicialOvercategory (ptMap E)) _⦋0⦌)
    (ha : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a) = i) :
    IsWeaklyContractible (((stdSimplex.face ({k} : Finset (Fin (n + 1)))).preimage
      (simplicialUndercategoryProjection (ptMap a) ≫
        simplicialOvercategoryProjection (ptMap E) ≫ p)) : SSet.{u}) := by
  let fFun : Fin 3 → Fin (n + 1) := fun t ↦ if t = 0 then i else if t = 1 then k else j
  let f : Fin 3 →o Fin (n + 1) :=
    ⟨fFun, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        simp_all [fFun, le_of_lt hik, le_of_lt hkj, le_of_lt (lt_trans hik hkj)]⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (ne_of_lt hik)
    · exact absurd hab (ne_of_lt (lt_trans hik hkj))
    · exact absurd hab (ne_of_gt hik)
    · rfl
    · exact absurd hab (ne_of_lt hkj)
    · exact absurd hab (ne_of_gt (lt_trans hik hkj))
    · exact absurd hab (ne_of_gt hkj)
    · rfl
  let φ : (Δ[2] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.Hom.mk f)
  obtain ⟨aφ, haφ_0, hEφ_2, ⟨eIso⟩⟩ :=
    middleSlice_preimage_iso_of_mono_simplex p f hf E hE a ha ({1} : Finset (Fin 3))
  have himg : ({1} : Finset (Fin 3)).image f = {k} := by
    ext x; simp only [Finset.mem_image, Finset.mem_singleton, exists_eq_left]; exact eq_comm
  let eImg := Subcomplex.eqToIso (by rw [himg] :
    (stdSimplex.face ({k} : Finset (Fin (n + 1)))).preimage
      (simplicialUndercategoryProjection (ptMap a) ≫ simplicialOvercategoryProjection (ptMap E) ≫ p) =
    (stdSimplex.face (({1} : Finset (Fin 3)).image f)).preimage
      (simplicialUndercategoryProjection (ptMap a) ≫ simplicialOvercategoryProjection (ptMap E) ≫ p))
  -- Identify `((stdSimplex.face {1}).preimage p₂φ)` with `MiddleSliceFiber pφ Eφ aφ`.
  let Mφ := pullback p φ
  let pφ : Mφ ⟶ Δ[2] := pullback.snd p φ
  let Eφ : Mφ _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (ptMap E)
    (ptMap (stdSimplex.obj₀Equiv.symm (Fin.last 2))) (by
      dsimp only [ptMap]
      rw [SSet.const_comp, SSet.const_comp]
      congr 1; apply stdSimplex.obj₀Equiv.injective; exact hE))
  let p₂φ : simplicialUndercategory (ptMap aφ) ⟶ Δ[2] :=
    simplicialUndercategoryProjection (ptMap aφ) ≫ simplicialOvercategoryProjection (ptMap Eφ) ≫ pφ
  have hmid_iso : ((stdSimplex.face ({1} : Finset (Fin 3))).preimage p₂φ : SSet.{u}) ≅
      MiddleSliceFiber pφ Eφ aφ := by
    have hsq := isPullback_subcomplex_preimage (stdSimplex.face ({1} : Finset (Fin 3))) p₂φ
    let e1 : (stdSimplex.face ({1} : Finset (Fin 3)) : SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := (stdSimplex.face ({1} : Finset (Fin 3))).lift
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) (by
            rintro ⟨r⟩ _ ⟨x, rfl⟩
            induction r using SimplexCategory.rec with | _ r =>
            rw [stdSimplex.mem_face_iff]; intro t
            change (1 : Fin 3) ∈ ({1} : Finset (Fin 3)); decide)
        hom_inv_id := by
          ext ⟨r⟩ ⟨x, hx⟩
          induction r using SimplexCategory.rec with | _ r =>
          apply Subtype.ext; apply stdSimplex.ext; intro t
          rw [stdSimplex.mem_face_iff] at hx
          have ht := hx t; simp at ht; exact ht.symm
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hsq' : IsPullback ((stdSimplex.face ({1} : Finset (Fin 3))).preimage p₂φ).ι
        (subcomplexPreimageLift (stdSimplex.face ({1} : Finset (Fin 3))) p₂φ ≫ e1.hom)
        p₂φ (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) :=
      IsPullback.of_iso hsq (Iso.refl _) (Iso.refl _) e1 (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by
          apply (Iso.cancel_iso_hom_left e1.symm _ _).1
          rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id]
          dsimp only [e1]; exact Subcomplex.lift_ι _ _)
    exact hsq'.isoPullback
  have hpφ_ifib : innerFibrations pφ :=
    innerFibrations.of_isPullback (IsPullback.of_hasPullback p φ) hp
  have hpφ_flat : IsFlatOverTriangle pφ (𝟙 Δ[2]) :=
    isFlatOverTriangle_of_isPullback (IsPullback.of_hasPullback p φ) (𝟙 Δ[2])
      (by rw [Category.id_comp]; exact hflat φ)
  have hwc : IsWeaklyContractible (MiddleSliceFiber pφ Eφ aφ) :=
    (isFlatOverTriangle_id_iff_middleSliceFiber pφ hpφ_ifib).1 hpφ_flat Eφ hEφ_2 aφ haφ_0
  exact (isWeaklyContractible_iff_of_iso (eImg ≪≫ eIso ≪≫ hmid_iso)).2 hwc

/-! ### 2. Lemma B.3.18 via Quillen's Theorem A + HTT 2.1.2.5 + Proposition B.3.2 -/

private theorem face_two_le_one_two {C : SSet.{u}} (q : C ⟶ Δ[3]) :
    (stdSimplex.face ({2} : Finset (Fin 4))).preimage q ≤
      (stdSimplex.face ({1, 2} : Finset (Fin 4))).preimage q := by
  rintro ⟨k⟩ x hx
  induction k using SimplexCategory.rec with | _ k =>
  change q.app (op ⦋k⦌) x ∈ (stdSimplex.face ({1, 2} : Finset (Fin 4))).obj (op ⦋k⦌)
  have hx' : q.app (op ⦋k⦌) x ∈ (stdSimplex.face ({2} : Finset (Fin 4))).obj (op ⦋k⦌) := hx
  rw [stdSimplex.mem_face_iff] at hx' ⊢
  intro t; have := hx' t; simp at this ⊢; exact Or.inr this

private noncomputable def middleSlice_three_case1_iso {M₂ : SSet.{u}} (p₂ : M₂ ⟶ Δ[3])
    (x : ((stdSimplex.face ({1, 2} : Finset (Fin 4))).preimage p₂ : SSet.{u}) _⦋0⦌)
    (hv1 : stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) x.1) = 1) :
    pullback (Subcomplex.homOfLE (face_two_le_one_two p₂))
        (simplicialUndercategoryProjection (ptMap x)) ≅
      ((stdSimplex.face ({2} : Finset (Fin 4))).preimage
        (simplicialUndercategoryProjection (ptMap x.1) ≫ p₂) : SSet.{u}) := by
  let N_sub : M₂.Subcomplex := (stdSimplex.face ({1, 2} : Finset (Fin 4))).preimage p₂
  let N₂_sub : M₂.Subcomplex := (stdSimplex.face ({2} : Finset (Fin 4))).preimage p₂
  let j : (N₂_sub : SSet.{u}) ⟶ (N_sub : SSet.{u}) := Subcomplex.homOfLE (face_two_le_one_two p₂)
  let p_M₂x : simplicialUndercategory (ptMap x.1) ⟶ Δ[3] :=
    simplicialUndercategoryProjection (ptMap x.1) ≫ p₂
  let toM₂ : pullback j (simplicialUndercategoryProjection (ptMap x)) ⟶
      simplicialUndercategory (ptMap x.1) :=
    pullback.snd j (simplicialUndercategoryProjection (ptMap x)) ≫
      simplicialUndercategoryChange (ptMap x) (𝟙 Δ[0]) N_sub.ι (r := ptMap x.1)
        (by rw [Category.id_comp]; rfl)
  have htoM₂_proj : toM₂ ≫ simplicialUndercategoryProjection (ptMap x.1) =
      pullback.fst j (simplicialUndercategoryProjection (ptMap x)) ≫ N₂_sub.ι := by
    dsimp only [toM₂]
    rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
      ← pullback.condition, Category.assoc]
    rfl
  let φ : pullback j (simplicialUndercategoryProjection (ptMap x)) ⟶
      ((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₂x : SSet.{u}) :=
    ((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₂x).lift toM₂ (by
      rintro ⟨k⟩ _ ⟨z, rfl⟩
      change (toM₂ ≫ p_M₂x).app (op k) z ∈ (stdSimplex.face ({2} : Finset (Fin 4))).obj (op k)
      dsimp only [p_M₂x]
      rw [← Category.assoc, htoM₂_proj, Category.assoc]
      exact ((pullback.fst j (simplicialUndercategoryProjection (ptMap x))).app (op k) z).2)
  have hφ_iso : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro k
    rcases k with ⟨k⟩
    induction k using SimplexCategory.rec with | _ k =>
    rw [isIso_iff_bijective]
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
    · apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply (cancel_mono N₂_sub.ι).1
        rw [Category.assoc, Category.assoc, ← htoM₂_proj, ← Category.assoc, ← Category.assoc]
        have h1 : SSet.yonedaEquiv.symm z₁ ≫ toM₂ = SSet.yonedaEquiv.symm z₂ ≫ toM₂ := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact congrArg Subtype.val hz
        exact congrArg (fun t ↦ t ≫ simplicialUndercategoryProjection (ptMap x.1)) h1
      · apply (simplicialUndercategoryHomEquiv (ptMap x) Δ[k]).injective
        apply Subtype.ext
        apply (cancel_mono N_sub.ι).1
        have h1 : SSet.yonedaEquiv.symm z₁ ≫ toM₂ = SSet.yonedaEquiv.symm z₂ ≫ toM₂ := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact congrArg Subtype.val hz
        have h1' : (SSet.yonedaEquiv.symm z₁ ≫ pullback.snd j (simplicialUndercategoryProjection (ptMap x))) ≫
            simplicialUndercategoryChange (ptMap x) (𝟙 Δ[0]) N_sub.ι (r := ptMap x.1)
              (by rw [Category.id_comp]; rfl) =
          (SSet.yonedaEquiv.symm z₂ ≫ pullback.snd j (simplicialUndercategoryProjection (ptMap x))) ≫
            simplicialUndercategoryChange (ptMap x) (𝟙 Δ[0]) N_sub.ι (r := ptMap x.1)
              (by rw [Category.id_comp]; rfl) := by
          simpa only [toM₂, Category.assoc] using h1
        have h2 := congrArg (fun t ↦ (simplicialUndercategoryHomEquiv (ptMap x.1) Δ[k] t).val) h1'
        rw [simplicialUndercategoryHomEquiv_change (r := ptMap x.1),
          simplicialUndercategoryHomEquiv_change (r := ptMap x.1)] at h2
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h2
        exact h2
    · let gw : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ M₂ :=
        (simplicialUndercategoryHomEquiv (ptMap x.1) Δ[k] (SSet.yonedaEquiv.symm w.1)).val
      have hgw_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ gw = ptMap x.1 :=
        (simplicialUndercategoryHomEquiv (ptMap x.1) Δ[k] (SSet.yonedaEquiv.symm w.1)).2
      have hgw_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ gw =
          SSet.yonedaEquiv.symm w.1 ≫ simplicialUndercategoryProjection (ptMap x.1) :=
        (simplicialUndercategoryProjection_homEquiv (ptMap x.1) _).symm
      have hgw_range : Subcomplex.range gw ≤ N_sub := by
        dsimp only [N_sub]
        rw [preimage_face_eq_fullSubcategory_stdSimplex p₂ ({1, 2} : Finset (Fin 4))]
        apply range_le_fullSubcategory_of_vertices
        intro v
        let v' : (Δ[0 + k + 1] : SSet.{u}) _⦋0⦌ := (simplicialJoinStdIso 0 k).hom.app (op ⦋0⦌) v
        have hv_eq : ptMap v ≫ gw = ptMap v' ≫ (simplicialJoinStdIso 0 k).inv ≫ gw := by
          dsimp only [ptMap, v']
          rw [← SSet.const_comp v (simplicialJoinStdIso 0 k).hom, Category.assoc, Iso.hom_inv_id_assoc]
        generalize ht : stdSimplex.obj₀Equiv v' = t
        by_cases ht0 : t = 0
        · have h1 : ptMap v' ≫ (simplicialJoinStdIso 0 k).inv = simplicialJoinInl Δ[0] Δ[k] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
            apply SSet.yonedaEquiv.injective
            rw [yonedaEquiv_const_eq]
            apply stdSimplex.ext; intro i; fin_cases i
            have h0 : (SSet.yonedaEquiv (stdSimplex.{u}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌))) 0 = 0 := by
              change (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌).toOrderHom 0 = 0
              rw [AugmentedSimplexCategory.inl'_eval]; rfl
            exact (ht.trans ht0).trans h0.symm
          have h2 : gw.app (op ⦋0⦌) v = x.1 := by
            have := congrArg SSet.yonedaEquiv (hv_eq.trans (by rw [← Category.assoc, h1, hgw_inl]))
            rw [SSet.yonedaEquiv_comp, yonedaEquiv_const_eq, yonedaEquiv_const_eq] at this
            exact this
          change stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) (gw.app (op ⦋0⦌) v)) ∈ ({1, 2} : Finset (Fin 4))
          rw [h2, hv1]; decide
        · have ht_gt : 0 < t.val := Nat.pos_of_ne_zero (fun h ↦ ht0 (Fin.ext h))
          let t₀ : Fin (k + 1) := ⟨t.val - 1, by omega⟩
          have h1 : ptMap v' ≫ (simplicialJoinStdIso 0 k).inv =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ t₀) ≫ simplicialJoinInr Δ[0] Δ[k] := by
            rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinStdIso_inr, ← stdSimplex.map_comp]
            apply SSet.yonedaEquiv.injective
            rw [yonedaEquiv_const_eq]
            apply stdSimplex.ext; intro i; fin_cases i
            have hv'_eq : v' 0 = t := ht
            apply Fin.ext
            change (v' 0).val =
              ((SimplexCategory.const ⦋0⦌ ⦋k⦌ t₀ ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌).toOrderHom 0).val
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
              AugmentedSimplexCategory.inr'_eval, hv'_eq]
            change t.val = (0 + 1) + (t.val - 1); omega
          have h2' : stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) (gw.app (op ⦋0⦌) v)) =
              (p_M₂x.app (op ⦋k⦌) w.1) t₀ := by
            have heq : ptMap v ≫ gw ≫ p₂ =
                stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ t₀) ≫ SSet.yonedaEquiv.symm w.1 ≫ p_M₂x := by
              rw [← Category.assoc (ptMap v), hv_eq, ← Category.assoc (ptMap v'),
                h1, Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr Δ[0] Δ[k]),
                hgw_inr, Category.assoc]
            have h3 := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) heq
            rw [SSet.yonedaEquiv_comp, yonedaEquiv_const_eq, yonedaEquiv_const_comp_stdSimplex,
              SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h3
            exact h3
          change stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) (gw.app (op ⦋0⦌) v)) ∈ ({1, 2} : Finset (Fin 4))
          have hw_mem : p_M₂x.app (op ⦋k⦌) w.1 ∈ (stdSimplex.face ({2} : Finset (Fin 4))).obj (op ⦋k⦌) := w.2
          rw [stdSimplex.mem_face_iff] at hw_mem
          rw [h2']
          have := hw_mem t₀; simp at this ⊢; exact Or.inr this
      let gwN : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ (N_sub : SSet.{u}) :=
        N_sub.lift gw hgw_range
      have hgwN_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ gwN = ptMap x := by
        apply (cancel_mono N_sub.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, hgw_inl]; rfl
      let wN : (Δ[k] : SSet.{u}) ⟶ simplicialUndercategory (ptMap x) :=
        (simplicialUndercategoryHomEquiv (ptMap x) Δ[k]).symm ⟨gwN, hgwN_inl⟩
      let wN₂ : (Δ[k] : SSet.{u}) ⟶ (N₂_sub : SSet.{u}) :=
        N₂_sub.lift (SSet.yonedaEquiv.symm w.1 ≫ simplicialUndercategoryProjection (ptMap x.1)) (by
          rintro ⟨r⟩ _ ⟨u, rfl⟩
          change ((SSet.yonedaEquiv.symm w.1 ≫ p_M₂x).app (op r)) u ∈
            (stdSimplex.face ({2} : Finset (Fin 4))).obj (op r)
          have hmem : p_M₂x.app (op ⦋k⦌) w.1 ∈ (stdSimplex.face ({2} : Finset (Fin 4))).obj (op ⦋k⦌) := w.2
          have hmap := (stdSimplex.face ({2} : Finset (Fin 4))).map (stdSimplex.objEquiv u).op hmem
          have hnat : ((SSet.yonedaEquiv.symm w.1 ≫ p_M₂x).app (op r)) u =
              (Δ[3] : SSet.{u}).map (stdSimplex.objEquiv u).op (p_M₂x.app (op ⦋k⦌) w.1) := by
            have h1 : (SSet.yonedaEquiv.symm w.1 ≫ p_M₂x).app (op r) u =
                SSet.yonedaEquiv (stdSimplex.map (stdSimplex.objEquiv u) ≫ SSet.yonedaEquiv.symm w.1 ≫ p_M₂x) := by
              rw [SSet.yonedaEquiv_comp]; congr 1
              exact (Equiv.apply_symm_apply _ _).symm
            rw [h1, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rwa [hnat])
      have hpb_cond : wN₂ ≫ j = wN ≫ simplicialUndercategoryProjection (ptMap x) := by
        apply (cancel_mono N_sub.ι).1
        rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
        have hwN_proj : wN ≫ simplicialUndercategoryProjection (ptMap x) =
            simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ gwN := by
          rw [simplicialUndercategoryProjection_homEquiv]
          dsimp only [wN]; rw [Equiv.apply_symm_apply]
        rw [hwN_proj, Category.assoc, Subcomplex.lift_ι, hgw_inr]
      let zHom : (Δ[k] : SSet.{u}) ⟶ pullback j (simplicialUndercategoryProjection (ptMap x)) :=
        pullback.lift wN₂ wN hpb_cond
      refine ⟨SSet.yonedaEquiv zHom, Subtype.ext ?_⟩
      have hz_comp : zHom ≫ toM₂ = SSet.yonedaEquiv.symm w.1 := by
        dsimp only [toM₂, zHom]
        rw [← Category.assoc, pullback.lift_snd]
        apply (simplicialUndercategoryHomEquiv (ptMap x.1) Δ[k]).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change (r := ptMap x.1)]
        simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        dsimp only [wN]; rw [Equiv.apply_symm_apply, Subcomplex.lift_ι]
      have h1 := congrArg SSet.yonedaEquiv hz_comp
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
      exact h1
  exact asIso φ

private theorem iteratedIso_hom_comp_projection {M₁ : SSet.{u}}
    (a : M₁ _⦋0⦌) (x : (simplicialUndercategory (ptMap a)) _⦋0⦌) :
    (simplicialUndercategoryIteratedIso (ptMap x)).hom ≫
        simplicialUndercategoryProjection
          (simplicialUndercategoryHomEquiv (ptMap a) Δ[0] (ptMap x)).val =
      simplicialUndercategoryProjection (ptMap x) ≫ simplicialUndercategoryProjection (ptMap a) := by
  let u := (simplicialUndercategoryHomEquiv (ptMap a) Δ[0] (ptMap x)).val
  ext ⟨k⟩ y
  induction k using SimplexCategory.rec with | _ k =>
  apply SSet.yonedaEquiv.symm.injective
  have hcomp := simplicialUndercategoryHomEquiv_comp_iteratedIso_hom (ptMap x)
    (SSet.yonedaEquiv.symm y)
  have hL := simplicialUndercategoryProjection_homEquiv u
    (SSet.yonedaEquiv.symm y ≫ (simplicialUndercategoryIteratedIso (ptMap x)).hom)
  have hR := simplicialUndercategoryProjection_homEquiv (ptMap x) (SSet.yonedaEquiv.symm y)
  have h1 : (SSet.yonedaEquiv.symm y ≫ (simplicialUndercategoryIteratedIso (ptMap x)).hom) ≫
      simplicialUndercategoryProjection u =
      (SSet.yonedaEquiv.symm y ≫ simplicialUndercategoryProjection (ptMap x)) ≫
        simplicialUndercategoryProjection (ptMap a) := by
    have hstep1 : (SSet.yonedaEquiv.symm y ≫ (simplicialUndercategoryIteratedIso (ptMap x)).hom) ≫
        simplicialUndercategoryProjection u =
        simplicialJoinInr (simplicialJoin Δ[0] Δ[0]) Δ[k] ≫
          (simplicialJoinAssocIso Δ[0] Δ[0] Δ[k]).hom ≫
            (simplicialUndercategoryHomEquiv (ptMap a) (simplicialJoin Δ[0] Δ[k])
              ((simplicialUndercategoryHomEquiv (ptMap x) Δ[k] (SSet.yonedaEquiv.symm y)).val)).val :=
      hL.trans (congrArg (simplicialJoinInr (simplicialJoin Δ[0] Δ[0]) Δ[k] ≫ ·) hcomp)
    rw [hstep1, ← Category.assoc, inr_simplicialJoinAssocIso_hom, Category.assoc,
      ← simplicialUndercategoryProjection_homEquiv (ptMap a), ← Category.assoc, ← hR]
  have := congrArg SSet.yonedaEquiv h1
  simpa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using this

private theorem exists_trivialKan_restrict_under {M₁ : SSet.{u}} [M₁.Quasicategory]
    (u : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M₁)
    (x₀ : M₁ _⦋0⦌) (hu_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ u = ptMap x₀) :
    ∃ r_rest : simplicialUndercategory u ⟶ simplicialUndercategory (ptMap x₀),
      trivialKanFibrations r_rest ∧
        r_rest ≫ simplicialUndercategoryProjection (ptMap x₀) =
          simplicialUndercategoryProjection u := by
  have hinr_ra : IsRightAnodyne (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) := by
    let eH : (horn 1 (1 : Fin 2) : SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := (horn 1 (1 : Fin 2)).lift (stdSimplex.δ (0 : Fin 2)) (by
          rintro ⟨r⟩ _ ⟨y, rfl⟩
          induction r using SimplexCategory.rec with | _ r =>
          rw [mem_horn_iff_notMem_range]
          refine ⟨0, by decide, ?_⟩
          rintro ⟨j, hj⟩
          have hval : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋r⦌) y j = 1 := by
            have hy0 : y j = 0 := Fin.eq_zero (y j)
            change Fin.succAbove (0 : Fin 2) (y j) = 1
            rw [hy0]; decide
          exact absurd (hval.symm.trans hj) (by decide))
        hom_inv_id := by
          ext ⟨r⟩ ⟨y, hy⟩
          induction r using SimplexCategory.rec with | _ r =>
          apply Subtype.ext; apply stdSimplex.ext; intro t
          rw [mem_horn_iff_notMem_range] at hy
          obtain ⟨k, hk1, hnot⟩ := hy
          have hk0 : k = 0 := by fin_cases k <;> simp_all
          subst hk0
          have hy0 : y t ≠ 0 := fun h ↦ hnot ⟨t, h⟩
          have hy1 : y t = 1 := by generalize y t = v at hy0; fin_cases v <;> simp_all
          exact hy1.symm
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hsq : Arrow.mk (horn 1 (1 : Fin 2)).ι ≅
        Arrow.mk (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
      Arrow.isoMk eH (simplicialJoinStdIso 0 0).symm (by
        apply (Iso.cancel_iso_hom_left eH.symm _ _).1
        dsimp only [Arrow.mk_hom]
        rw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.symm_hom, ← Category.assoc, Iso.eq_comp_inv,
          simplicialJoinStdIso_inr]
        dsimp only [eH]
        rw [Subcomplex.lift_ι]
        exact (congrArg stdSimplex.map (by decide)).symm)
    have hhorn_ra : rightAnodyneExtensions (horn 1 (1 : Fin 2)).ι := by
      intro X Y q hq
      exact (isRightFibration_iff_rightFibrations q).2 hq 0 1 (by decide)
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).2 (fun X Y q hq ↦ by
      have := hhorn_ra q hq
      exact HasLiftingProperty.of_arrow_iso_left hsq q)
  have hterm_ifib : InnerFibration (terminal.from M₁) :=
    (innerFibration_iff _).2 (by
      intro A B k hk
      rw [innerHornInclusions_eq_iSup] at hk
      simp only [MorphismProperty.iSup_iff] at hk
      obtain ⟨r, ⟨t, ht0, htr⟩⟩ := hk
      exact ⟨fun {f g} _ ↦ by
        obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling ht0 htr f
        exact ⟨⟨⟨l, hl.symm, terminal.hom_ext _ _⟩⟩⟩⟩)
  have hcomp_tk : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison
        (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) u (terminal.from M₁)) :=
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne
      (simplicialJoinInr Δ[0] Δ[0]) hinr_ra u (terminal.from M₁)
  have hterm_iso : ∀ {K : SSet.{u}} (q : K ⟶ ⊤_ SSet.{u}),
      IsIso (terminal.from (simplicialUndercategory q)) := by
    intro K q
    refine ⟨⟨{ app := fun m ↦ TypeCat.ofHom fun _ ↦
                 SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv q Δ[m.unop.len]).symm
                   ⟨terminal.from _, terminal.hom_ext _ _⟩)
               naturality := fun m₁ m₂ f ↦ by
                 ext z
                 apply SSet.yonedaEquiv.symm.injective
                 apply (simplicialUndercategoryHomEquiv q Δ[m₂.unop.len]).injective
                 apply Subtype.ext; exact terminal.hom_ext _ _ },
      by
        ext ⟨m⟩ z
        apply SSet.yonedaEquiv.symm.injective
        apply (simplicialUndercategoryHomEquiv q Δ[m.len]).injective
        apply Subtype.ext; exact terminal.hom_ext _ _,
      terminal.hom_ext _ _⟩⟩
  let r_rel := simplicialUndercategoryRelativeComparison
    (simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) u (terminal.from M₁)
  let f_post := simplicialUndercategoryChange
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ u) (𝟙 Δ[0]) (terminal.from M₁)
    (by rw [Category.id_comp, Category.assoc])
  let f_rest := simplicialUndercategoryChange (u ≫ terminal.from M₁)
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) (𝟙 (⊤_ SSet.{u}))
    (by rw [Category.comp_id])
  have hR_iso : IsIso f_rest := by
    have : IsIso (terminal.from (simplicialUndercategory (u ≫ terminal.from M₁))) :=
      hterm_iso (u ≫ terminal.from M₁)
    have : IsIso (terminal.from (simplicialUndercategory
        (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ u ≫ terminal.from M₁))) :=
      hterm_iso (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ u ≫ terminal.from M₁)
    have hcomp_eq : f_rest ≫ terminal.from _ = terminal.from _ := terminal.hom_ext _ _
    have : IsIso (f_rest ≫ terminal.from _) := by rw [hcomp_eq]; infer_instance
    exact IsIso.of_isIso_comp_right f_rest (terminal.from _)
  have : IsIso (pullback.fst f_post f_rest) := inferInstance
  let r_rest : simplicialUndercategory u ⟶ simplicialUndercategory (ptMap x₀) :=
    r_rel ≫ pullback.fst f_post f_rest ≫ (eqToIso (by rw [hu_inr])).hom
  refine ⟨r_rest, ?_, ?_⟩
  · exact trivialKanFibrations.comp_mem _ _ hcomp_tk
      (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
        (trivialKanFibrations.of_isIso _))
  · have heq_proj : ∀ {q₁ q₂ : (Δ[0] : SSet.{u}) ⟶ M₁} (h : q₁ = q₂),
        (eqToIso (by rw [h]) : simplicialUndercategory q₁ ≅ simplicialUndercategory q₂).hom ≫
          simplicialUndercategoryProjection q₂ = simplicialUndercategoryProjection q₁ := by
      rintro q _ rfl; exact Category.id_comp _
    have hfst : r_rel ≫ pullback.fst f_post f_rest =
        simplicialUndercategoryChange u (simplicialJoinInr Δ[0] Δ[0]) (𝟙 M₁)
          (by rw [Category.comp_id]) :=
      simplicialUndercategoryRelativeComparison_fst (simplicialJoinInr Δ[0] Δ[0]) u (terminal.from M₁)
    dsimp only [r_rest]
    rw [Category.assoc, Category.assoc, heq_proj hu_inr, ← Category.assoc r_rel, hfst,
      simplicialUndercategoryChange_projection, Category.comp_id]

private theorem middleSlice_three_case1_wc {M : SSet.{u}} (p : M ⟶ Δ[3])
    (hp : innerFibrations p) (hflat : IsFlat p)
    (E : M _⦋0⦌) (hE : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E) = 3)
    (a : (simplicialOvercategory (ptMap E)) _⦋0⦌)
    (x : (simplicialUndercategory (ptMap a)) _⦋0⦌)
    (hv1 : stdSimplex.obj₀Equiv ((simplicialUndercategoryProjection (ptMap a) ≫
      simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) x) = 1) :
    IsWeaklyContractible (((stdSimplex.face ({2} : Finset (Fin 4))).preimage
      (simplicialUndercategoryProjection (ptMap x) ≫
        simplicialUndercategoryProjection (ptMap a) ≫
          simplicialOvercategoryProjection (ptMap E) ≫ p)) : SSet.{u}) := by
  have : (Δ[3] : SSet.{u}).Quasicategory := stdSimplex_quasicategory 3
  have : InnerFibration p := (innerFibration_iff p).2 hp
  have : M.Quasicategory := quasicategory_of_innerFibration p
  let M₁ := simplicialOvercategory (ptMap E)
  let π₁ : M₁ ⟶ M := simplicialOvercategoryProjection (ptMap E)
  have : InnerFibration π₁ := (innerFibration_iff π₁).2
    (innerFibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection (ptMap E)))
  have : M₁.Quasicategory := quasicategory_of_innerFibration π₁
  let M₂ := simplicialUndercategory (ptMap a)
  let π₂ : M₂ ⟶ M₁ := simplicialUndercategoryProjection (ptMap a)
  let p₂ : M₂ ⟶ Δ[3] := π₂ ≫ π₁ ≫ p
  let p_M₂x : simplicialUndercategory (ptMap x) ⟶ Δ[3] :=
    simplicialUndercategoryProjection (ptMap x) ≫ p₂
  let u : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ M₁ :=
    (simplicialUndercategoryHomEquiv (ptMap a) Δ[0] (ptMap x)).val
  let x₀ : M₁ _⦋0⦌ := π₂.app (op ⦋0⦌) x
  have hu_inr : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ u = ptMap x₀ :=
    (simplicialUndercategoryProjection_homEquiv (ptMap a) (ptMap x)).symm.trans (SSet.const_comp x _)
  obtain ⟨r_rest, hr_rest_tk, hr_rest_proj⟩ := exists_trivialKan_restrict_under u x₀ hu_inr
  let f_res : simplicialUndercategory (ptMap x) ⟶ simplicialUndercategory (ptMap x₀) :=
    (simplicialUndercategoryIteratedIso (ptMap x)).hom ≫ r_rest
  have hf_res_tk : trivialKanFibrations f_res :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _) hr_rest_tk
  have hf_res_proj : f_res ≫ simplicialUndercategoryProjection (ptMap x₀) =
      simplicialUndercategoryProjection (ptMap x) ≫ π₂ := by
    dsimp only [f_res]
    rw [Category.assoc, hr_rest_proj]
    exact iteratedIso_hom_comp_projection a x
  have hf_res_p : f_res ≫ simplicialUndercategoryProjection (ptMap x₀) ≫ π₁ ≫ p = p_M₂x := by
    rw [← Category.assoc, hf_res_proj, Category.assoc]
  let p_M₁x₀ : simplicialUndercategory (ptMap x₀) ⟶ Δ[3] :=
    simplicialUndercategoryProjection (ptMap x₀) ≫ π₁ ≫ p
  let f_fib : ((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₂x : SSet.{u}) ⟶
      ((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₁x₀ : SSet.{u}) :=
    ((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₁x₀).lift
      (((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₂x).ι ≫ f_res) (by
        rintro ⟨r⟩ _ ⟨z, rfl⟩
        change (f_res ≫ p_M₁x₀).app (op r) z.1 ∈ (stdSimplex.face ({2} : Finset (Fin 4))).obj (op r)
        rw [hf_res_p]; exact z.2)
  have hf_fib_pb : IsPullback ((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₂x).ι f_fib
      f_res ((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₁x₀).ι := by
    have h1 := isPullback_subcomplex_preimage (stdSimplex.face ({2} : Finset (Fin 4))) p_M₂x
    have h2 := isPullback_subcomplex_preimage (stdSimplex.face ({2} : Finset (Fin 4))) p_M₁x₀
    have hcomm : f_fib ≫ subcomplexPreimageLift (stdSimplex.face ({2} : Finset (Fin 4))) p_M₁x₀ =
        subcomplexPreimageLift (stdSimplex.face ({2} : Finset (Fin 4))) p_M₂x := by
      apply (cancel_mono (stdSimplex.face ({2} : Finset (Fin 4))).ι).1
      rw [Category.assoc, subcomplexPreimageLift_ι, subcomplexPreimageLift_ι,
        ← Category.assoc, Subcomplex.lift_ι, Category.assoc, hf_res_p]
    refine (IsPullback.of_right ?_ (Subcomplex.lift_ι _ _) h2.flip).flip
    rw [hcomm, hf_res_p]; exact h1.flip
  have hf_fib_tk : trivialKanFibrations f_fib :=
    trivialKanFibrations.of_isPullback hf_fib_pb hf_res_tk
  have hwc_x₀ : IsWeaklyContractible (((stdSimplex.face ({2} : Finset (Fin 4))).preimage p_M₁x₀) : SSet.{u}) :=
    isWeaklyContractible_middleSlice_single_of_isFlat p hp hflat (by decide : (1 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3) E hE x₀ hv1
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hf_fib_tk)).2 hwc_x₀

private theorem middleSlice_three_case2_wc {M₂ : SSet.{u}} [M₂.Quasicategory] (p₂ : M₂ ⟶ Δ[3])
    (x : ((stdSimplex.face ({1, 2} : Finset (Fin 4))).preimage p₂ : SSet.{u}) _⦋0⦌)
    (hv2 : stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) x.1) = 2) :
    IsWeaklyContractible (pullback (Subcomplex.homOfLE (face_two_le_one_two p₂))
      (simplicialUndercategoryProjection (ptMap x))) := by
  let N_sub : M₂.Subcomplex := (stdSimplex.face ({1, 2} : Finset (Fin 4))).preimage p₂
  let N₂_sub : M₂.Subcomplex := (stdSimplex.face ({2} : Finset (Fin 4))).preimage p₂
  let j : (N₂_sub : SSet.{u}) ⟶ (N_sub : SSet.{u}) := Subcomplex.homOfLE (face_two_le_one_two p₂)
  have hx_N₂ : x.1 ∈ N₂_sub.obj (op ⦋0⦌) := by
    change p₂.app (op ⦋0⦌) x.1 ∈ (stdSimplex.face ({2} : Finset (Fin 4))).obj (op ⦋0⦌)
    rw [stdSimplex.mem_face_iff]; intro t; fin_cases t
    change stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) x.1) ∈ ({2} : Finset (Fin 4))
    rw [hv2]; decide
  let x' : (N₂_sub : SSet.{u}) _⦋0⦌ := ⟨x.1, hx_N₂⟩
  have hN₂_ifib : innerFibrations N₂_sub.ι := innerFibrations_preimage_face_ι p₂ _
  have : InnerFibration N₂_sub.ι := (innerFibration_iff N₂_sub.ι).2 hN₂_ifib
  have : (N₂_sub : SSet.{u}).Quasicategory := quasicategory_of_innerFibration N₂_sub.ι
  have : InnerFibration (simplicialUndercategoryProjection (ptMap x')) :=
    (innerFibration_iff _).2
      (innerFibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection (ptMap x')))
  have : (simplicialUndercategory (ptMap x')).Quasicategory :=
    quasicategory_of_innerFibration (simplicialUndercategoryProjection (ptMap x'))
  have hinit : IsInitial (simplicialUndercategory (ptMap x')) (underIdVertex x') :=
    isInitial_underIdVertex x'
  have hwc_u : IsWeaklyContractible (simplicialUndercategory (ptMap x')) :=
    isWeaklyContractible_of_isInitial hinit
  have hjx : j.app (op ⦋0⦌) x' = x := Subtype.ext rfl
  let fwd : simplicialUndercategory (ptMap x') ⟶
      pullback j (simplicialUndercategoryProjection (ptMap x)) :=
    pullback.lift (simplicialUndercategoryProjection (ptMap x'))
      (simplicialUndercategoryChange (ptMap x') (𝟙 Δ[0]) j (r := ptMap x) (by
        rw [Category.id_comp, SSet.const_comp, hjx]))
      (by rw [simplicialUndercategoryChange_projection])
  have hfwd_iso : IsIso fwd := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro k
    rcases k with ⟨k⟩
    induction k using SimplexCategory.rec with | _ k =>
    rw [isIso_iff_bijective]
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
    · apply SSet.yonedaEquiv.symm.injective
      apply (simplicialUndercategoryHomEquiv (ptMap x') Δ[k]).injective
      apply Subtype.ext
      have : Mono j := mono_of_mono_fac (Subcomplex.homOfLE_ι (face_two_le_one_two p₂))
      apply (cancel_mono j).1
      have h1 : SSet.yonedaEquiv.symm z₁ ≫ fwd ≫ pullback.snd _ _ =
          SSet.yonedaEquiv.symm z₂ ≫ fwd ≫ pullback.snd _ _ := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1; apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hz]
      dsimp only [fwd] at h1
      rw [pullback.lift_snd] at h1
      have h2 := congrArg (fun t ↦ (simplicialUndercategoryHomEquiv (ptMap x) Δ[k] t).val) h1
      rw [simplicialUndercategoryHomEquiv_change (r := ptMap x),
        simplicialUndercategoryHomEquiv_change (r := ptMap x)] at h2
      simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h2
      exact h2
    · let gN : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ (N_sub : SSet.{u}) :=
        (simplicialUndercategoryHomEquiv (ptMap x) Δ[k]
          (SSet.yonedaEquiv.symm w ≫ pullback.snd j (simplicialUndercategoryProjection (ptMap x)))).val
      have hgN_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ gN = ptMap x :=
        (simplicialUndercategoryHomEquiv (ptMap x) Δ[k] _).2
      have hgN_range : Subcomplex.range (gN ≫ N_sub.ι) ≤ N₂_sub := by
        rintro ⟨r⟩ _ ⟨u, rfl⟩
        induction r using SimplexCategory.rec with | _ r =>
        change (gN ≫ N_sub.ι ≫ p₂).app (op ⦋r⦌) u ∈ (stdSimplex.face ({2} : Finset (Fin 4))).obj (op ⦋r⦌)
        rw [stdSimplex.mem_face_iff]
        intro t
        have hle : (2 : Fin 4) ≤ ((gN ≫ N_sub.ι ≫ p₂).app (op ⦋r⦌) u) t := by
          let ut : Fin (0 + k + 1 + 1) :=
            (SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫ (simplicialJoinStdIso 0 k).hom)) t
          have h0_le : (0 : Fin (0 + k + 1 + 1)) ≤ ut := Fin.zero_le ut
          have hmon := (stdSimplex.objEquiv (SSet.yonedaEquiv
            ((simplicialJoinStdIso 0 k).inv ≫ gN ≫ N_sub.ι ≫ p₂))).toOrderHom.monotone h0_le
          have h0_eq : (SSet.yonedaEquiv ((simplicialJoinStdIso 0 k).inv ≫ gN ≫ N_sub.ι ≫ p₂)) 0 = 2 := by
            have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1⦌ 0) ≫ (simplicialJoinStdIso 0 k).inv =
                simplicialJoinInl Δ[0] Δ[k] := by
              rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
              exact congrArg stdSimplex.map (by
                ext i : 3; fin_cases i
                rw [AugmentedSimplexCategory.inl'_eval]; rfl)
            have hval : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + k + 1⦌ 0) ≫
                (simplicialJoinStdIso 0 k).inv ≫ gN ≫ N_sub.ι ≫ p₂ = ptMap (p₂.app (op ⦋0⦌) x.1) := by
              rw [← Category.assoc, hδ, ← Category.assoc, hgN_inl, SSet.const_comp]; rfl
            have := congrArg (fun q ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv q)) hval
            rw [yonedaEquiv_const_eq, yonedaEquiv_const_comp_stdSimplex] at this
            exact this.trans hv2
          have ht_eq : (SSet.yonedaEquiv ((simplicialJoinStdIso 0 k).inv ≫ gN ≫ N_sub.ι ≫ p₂)) ut =
              ((gN ≫ N_sub.ι ≫ p₂).app (op ⦋r⦌) u) t := by
            have hcomp : (SSet.yonedaEquiv.symm u ≫ (simplicialJoinStdIso 0 k).hom) ≫
                ((simplicialJoinStdIso 0 k).inv ≫ gN ≫ N_sub.ι ≫ p₂) =
                SSet.yonedaEquiv.symm u ≫ gN ≫ N_sub.ι ≫ p₂ := by
              rw [Category.assoc, Iso.hom_inv_id_assoc]
            have h1 := congrArg SSet.yonedaEquiv hcomp
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
              Equiv.apply_symm_apply] at h1
            have hut : ((simplicialJoinStdIso 0 k).hom.app (op ⦋r⦌) u) t = ut := by
              dsimp only [ut]; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            rw [← hut, ← stdSimplex_hom_app_apply]
            exact congrArg (fun z : (Δ[3] : SSet.{u}) _⦋r⦌ ↦ z t) h1
          change (SSet.yonedaEquiv ((simplicialJoinStdIso 0 k).inv ≫ gN ≫ N_sub.ι ≫ p₂)) 0 ≤
            (SSet.yonedaEquiv ((simplicialJoinStdIso 0 k).inv ≫ gN ≫ N_sub.ι ≫ p₂)) ut at hmon
          rw [h0_eq, ht_eq] at hmon
          exact hmon
        have hmemN : (gN ≫ N_sub.ι ≫ p₂).app (op ⦋r⦌) u ∈
            (stdSimplex.face ({1, 2} : Finset (Fin 4))).obj (op ⦋r⦌) := (gN.app (op ⦋r⦌) u).2
        rw [stdSimplex.mem_face_iff] at hmemN
        have htN := hmemN t
        simp only [Finset.mem_insert, Finset.mem_singleton] at htN ⊢
        rcases htN with h1 | h2
        · rw [h1] at hle; exact absurd hle (by decide)
        · exact h2
      let gN₂ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ⟶ (N₂_sub : SSet.{u}) :=
        N₂_sub.lift (gN ≫ N_sub.ι) hgN_range
      have hgN₂_j : gN₂ ≫ j = gN := by
        apply (cancel_mono N_sub.ι).1
        rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
      have hgN₂_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[k] : SSet.{u}) ≫ gN₂ = ptMap x' := by
        have : Mono j := mono_of_mono_fac (Subcomplex.homOfLE_ι (face_two_le_one_two p₂))
        apply (cancel_mono j).1
        rw [Category.assoc, hgN₂_j, hgN_inl, SSet.const_comp, hjx]
      let zHom : (Δ[k] : SSet.{u}) ⟶ simplicialUndercategory (ptMap x') :=
        (simplicialUndercategoryHomEquiv (ptMap x') Δ[k]).symm ⟨gN₂, hgN₂_inl⟩
      refine ⟨SSet.yonedaEquiv zHom, ?_⟩
      have hz_eq : zHom ≫ fwd = SSet.yonedaEquiv.symm w := by
        apply pullback.hom_ext
        · dsimp only [fwd]; rw [Category.assoc, pullback.lift_fst]
          have : Mono j := mono_of_mono_fac (Subcomplex.homOfLE_ι (face_two_le_one_two p₂))
          apply (cancel_mono j).1
          rw [Category.assoc, Category.assoc, pullback.condition,
            ← Category.assoc zHom, simplicialUndercategoryProjection_homEquiv, Category.assoc]
          dsimp only [zHom]; rw [Equiv.apply_symm_apply, hgN₂_j]
          exact (simplicialUndercategoryProjection_homEquiv (ptMap x) _).symm
        · dsimp only [fwd]; rw [Category.assoc, pullback.lift_snd]
          apply (simplicialUndercategoryHomEquiv (ptMap x) Δ[k]).injective
          apply Subtype.ext
          rw [simplicialUndercategoryHomEquiv_change (r := ptMap x)]
          simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
          dsimp only [zHom]; rw [Equiv.apply_symm_apply]; exact hgN₂_j
      have h1 := congrArg SSet.yonedaEquiv hz_eq
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
      exact h1
  exact (isWeaklyContractible_iff_of_iso (asIso fwd)).1 hwc_u

/-- **Higher Algebra, Lemma B.3.18.**
If `p : M ⟶ Δ[3]` is a flat inner fibration, `E ∈ M₃`, and `a ∈ M_{/E}` lies over `0`, then
`N = ((M_{/E})_{a/}) ×_{Δ[3]} Δ{1, 2}` is weakly contractible. -/
theorem isWeaklyContractible_middleSlice_three {M : SSet.{u}} (p : M ⟶ Δ[3])
    (hp : innerFibrations p) (hflat : IsFlat p)
    (E : M _⦋0⦌) (hE : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) E) = 3)
    (a : (simplicialOvercategory (ptMap E)) _⦋0⦌)
    (ha : stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection (ptMap E) ≫ p).app (op ⦋0⦌) a) = 0) :
    IsWeaklyContractible (((stdSimplex.face ({1, 2} : Finset (Fin 4))).preimage
      (simplicialUndercategoryProjection (ptMap a) ≫
        simplicialOvercategoryProjection (ptMap E) ≫ p)) : SSet.{u}) := by
  have : (Δ[3] : SSet.{u}).Quasicategory := stdSimplex_quasicategory 3
  have : InnerFibration p := (innerFibration_iff p).2 hp
  have : M.Quasicategory := quasicategory_of_innerFibration p
  let M₁ := simplicialOvercategory (ptMap E)
  let π₁ : M₁ ⟶ M := simplicialOvercategoryProjection (ptMap E)
  have : InnerFibration π₁ := (innerFibration_iff π₁).2
    (innerFibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection (ptMap E)))
  have : M₁.Quasicategory := quasicategory_of_innerFibration π₁
  let M₂ := simplicialUndercategory (ptMap a)
  let π₂ : M₂ ⟶ M₁ := simplicialUndercategoryProjection (ptMap a)
  have : InnerFibration π₂ := (innerFibration_iff π₂).2
    (innerFibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection (ptMap a)))
  have : M₂.Quasicategory := quasicategory_of_innerFibration π₂
  let p₂ : M₂ ⟶ Δ[3] := π₂ ≫ π₁ ≫ p
  let N_sub : M₂.Subcomplex := (stdSimplex.face ({1, 2} : Finset (Fin 4))).preimage p₂
  let N₂_sub : M₂.Subcomplex := (stdSimplex.face ({2} : Finset (Fin 4))).preimage p₂
  have : InnerFibration N_sub.ι := (innerFibration_iff N_sub.ι).2 (innerFibrations_preimage_face_ι p₂ _)
  have : (N_sub : SSet.{u}).Quasicategory := quasicategory_of_innerFibration N_sub.ι
  have hN₂_wc : IsWeaklyContractible (N₂_sub : SSet.{u}) :=
    isWeaklyContractible_middleSlice_single_of_isFlat p hp hflat (by decide : (0 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3) E hE a ha
  let j : (N₂_sub : SSet.{u}) ⟶ (N_sub : SSet.{u}) := Subcomplex.homOfLE (face_two_le_one_two p₂)
  have hj_cofinal : IsCofinal j := by
    rw [isCofinal_iff_isWeaklyContractible_pullback]
    intro x
    have hx_mem : p₂.app (op ⦋0⦌) x.1 ∈ (stdSimplex.face ({1, 2} : Finset (Fin 4))).obj (op ⦋0⦌) := x.2
    rw [stdSimplex.mem_face_iff] at hx_mem
    have hv : stdSimplex.obj₀Equiv (p₂.app (op ⦋0⦌) x.1) ∈ ({1, 2} : Finset (Fin 4)) := hx_mem 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv1 | hv2
    · exact (isWeaklyContractible_iff_of_iso (middleSlice_three_case1_iso p₂ x hv1)).2
        (middleSlice_three_case1_wc p hp hflat E hE a x.1 hv1)
    · exact middleSlice_three_case2_wc p₂ x hv2
  have hj_geom : simplicialGeometricWeakEquivalences j :=
    simplicialGeometricWeakEquivalences_of_isCofinal hj_cofinal
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hj_geom).1 hN₂_wc

end

end HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
