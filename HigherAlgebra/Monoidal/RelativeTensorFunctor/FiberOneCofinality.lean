module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.FiberOnePhi
public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
public import HigherToposTheory.Chapter4.WeaklyContractibleColimits
public import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
public import LeanFormalizations.Quasicategories.NerveJoin
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Cofinality of `phiFunctor` into the fiber-1 comma link

Provides exposed comma-link helpers (`relJoinPt`, `relJoinFunctor`, `relCostructuredCone`, `toLink`)
and proves `hasInitialFactorizations_phiFunctor`, `isCofinal_toLink_phiFunctor`, and
`exists_cofinal_commaLink`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Nerve (HasInitialFactorizations nerveToFullSubcategory
  nerveToFullSubcategory_ι objectsOf)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (nerveJoinIso_inl nerveJoinIso_inr nerveJoinIso_naturality)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

/-! ### Exposed comma-link and costructured-cone helpers -/

section CommaLinkHelpers

abbrev RelPt : Type u := Discrete PUnit.{u + 1}
abbrev relPt : RelPt.{u} := ⟨PUnit.unit⟩

variable {T T' A D E : Type u} [SmallCategory T] [SmallCategory T'] [SmallCategory A]
  [SmallCategory D] [SmallCategory E] {j : A ⥤ D} {d : D}

private theorem nerveMap_ext_rel {F G : T ⥤ D} (h : nerveMap F = nerveMap G) : F = G :=
  congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective
    (show nerveFunctor.map (X := Cat.of T) (Y := Cat.of D) F.toCatHom =
      nerveFunctor.map (X := Cat.of T) (Y := Cat.of D) G.toCatHom from h))

private theorem isIso_joinMap_rel {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    [IsIso f] [IsIso g] : IsIso (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  have : IsIso (f ×ₘ g) := (isIso_prod_iff ..).2 ⟨‹_›, ‹_›⟩
  infer_instance

instance isIso_const_relPt :
    IsIso (SSet.const (nerveVertex relPt) : (Δ[0] : SSet.{u}) ⟶ nerve RelPt.{u}) :=
  ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by
    ext ⟨n⟩ x⟩

def relJoinPt (T : Type u) [SmallCategory T] :
    simplicialJoin (nerve T) (Δ[0] : SSet.{u}) ⟶ nerve (Join T RelPt.{u}) :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.const (nerveVertex relPt)) ≫ (nerveJoinIso T RelPt.{u}).inv

instance isIso_relJoinPt (T : Type u) [SmallCategory T] : IsIso (relJoinPt T) := by
  have := isIso_joinMap_rel (𝟙 (nerve T)) (SSet.const (nerveVertex relPt) : (Δ[0] : SSet.{u}) ⟶ nerve RelPt.{u})
  exact inferInstanceAs (IsIso (_ ≫ (nerveJoinIso T RelPt.{u}).inv))

theorem inl_relJoinPt :
    simplicialJoinInl (nerve T) (Δ[0] : SSet.{u}) ≫ relJoinPt T = nerveMap (Join.inclLeft _ _) := by
  rw [relJoinPt, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, Category.id_comp]
  exact nerveJoinIso_inl _ _

theorem inr_relJoinPt :
    simplicialJoinInr (nerve T) (Δ[0] : SSet.{u}) ≫ relJoinPt T =
      SSet.const (nerveVertex (Join.right relPt)) := by
  rw [relJoinPt, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  refine (congrArg (_ ≫ ·) (nerveJoinIso_inr _ _)).trans ((SSet.const_comp _ _).trans ?_)
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

theorem map_relJoinPt (M : T' ⥤ T) :
    simplicialJoinBifunctor.map (nerveMap M ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ relJoinPt T =
      relJoinPt T' ≫ nerveMap (Join.mapPair M (𝟭 _)) := by
  have h : (nerveJoinIso T' RelPt.{u}).inv ≫ nerveMap (Join.mapPair M (𝟭 _)) =
      simplicialJoinBifunctor.map (nerveMap M ×ₘ nerveMap (𝟭 RelPt.{u})) ≫
        (nerveJoinIso T RelPt.{u}).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact nerveJoinIso_naturality M (𝟭 _)
  rw [relJoinPt, relJoinPt, Category.assoc, h, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem relJoinPt_surjective (c : simplicialJoin (nerve T) (Δ[0] : SSet.{u}) ⟶ nerve D) :
    ∃ Φ : Join T RelPt.{u} ⥤ D, relJoinPt T ≫ nerveMap Φ = c :=
  ⟨nerveFunctorPreimage (inv (relJoinPt T) ≫ c), by
    rw [nerveMap_nerveFunctorPreimage, IsIso.hom_inv_id_assoc]⟩

def relJoinFunctor (L : T ⥤ CostructuredArrow j d) : Join T RelPt.{u} ⥤ D :=
  Join.mkFunctor (L ⋙ CostructuredArrow.proj j d ⋙ j) ((Functor.const _).obj d)
    { app p := (L.obj p.1).hom
      naturality := by
        rintro ⟨X, _⟩ ⟨Y, _⟩ ⟨g, _⟩
        change j.map (L.map g).left ≫ (L.obj Y).hom = (L.obj X).hom ≫ 𝟙 d
        rw [Category.comp_id, CostructuredArrow.w] }

def relCostructuredCone (L : T ⥤ CostructuredArrow j d) :
    simplicialJoin (nerve T) (Δ[0] : SSet.{u}) ⟶ nerve D :=
  relJoinPt T ≫ nerveMap (relJoinFunctor L)

theorem inl_relCostructuredCone (L : T ⥤ CostructuredArrow j d) :
    simplicialJoinInl _ _ ≫ relCostructuredCone L = nerveMap (L ⋙ CostructuredArrow.proj j d ⋙ j) := by
  rw [relCostructuredCone, ← Category.assoc, inl_relJoinPt]
  rfl

theorem inr_relCostructuredCone (L : T ⥤ CostructuredArrow j d) :
    simplicialJoinInr _ _ ≫ relCostructuredCone L = SSet.const (nerveVertex d) := by
  rw [relCostructuredCone, ← Category.assoc, inr_relJoinPt, SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

theorem relCostructuredCone_comp_nerveMap (L : T ⥤ CostructuredArrow j d) (G : D ⥤ E) :
    relCostructuredCone L ≫ nerveMap G = relCostructuredCone (L ⋙ CostructuredArrow.post j G d) := by
  have h : relJoinFunctor L ⋙ G = relJoinFunctor (L ⋙ CostructuredArrow.post j G d) := by
    refine Functor.hext (by rintro (x | x) <;> rfl) ?_
    rintro (x | x) (y | y) f
    exacts [HEq.rfl, HEq.rfl, PEmpty.elim f, heq_of_eq (G.map_id d)]
  rw [relCostructuredCone, relCostructuredCone, Category.assoc, ← h]
  rfl

theorem map_relCostructuredCone (M : T' ⥤ T) (L : T ⥤ CostructuredArrow j d) :
    simplicialJoinBifunctor.map (nerveMap M ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ relCostructuredCone L =
      relCostructuredCone (M ⋙ L) := by
  have h : Join.mapPair M (𝟭 _) ⋙ relJoinFunctor L = relJoinFunctor (M ⋙ L) := by
    refine Functor.hext (by rintro (x | x) <;> rfl) ?_
    rintro (x | x) (y | y) f
    exacts [HEq.rfl, HEq.rfl, PEmpty.elim f, HEq.rfl]
  rw [relCostructuredCone, ← Category.assoc, map_relJoinPt, Category.assoc, relCostructuredCone, ← h]
  rfl

private theorem relJoinFunctor_surjective (Y : T ⥤ A) (Φ : Join T RelPt.{u} ⥤ D)
    (h : Join.inclLeft _ _ ⋙ Φ = Y ⋙ j) (h' : Φ.obj (Join.right relPt) = d) :
    ∃ L : T ⥤ CostructuredArrow j d, L ⋙ CostructuredArrow.proj j d = Y ∧ relJoinFunctor L = Φ := by
  subst h'
  have ho (t : T) : j.obj (Y.obj t) = Φ.obj (Join.left t) := (Functor.congr_obj h t).symm
  have hf {s t : T} (f : s ⟶ t) : j.map (Y.map f) =
      eqToHom (ho s) ≫ Φ.map ((Join.inclLeft T RelPt.{u}).map f) ≫ eqToHom (ho t).symm :=
    Functor.congr_hom h.symm f
  let L : T ⥤ CostructuredArrow j (Φ.obj (Join.right relPt)) :=
    { obj t := .mk (Y := Y.obj t) (eqToHom (ho t) ≫ Φ.map (Join.edge t relPt))
      map {s t} f := CostructuredArrow.homMk (Y.map f) (by
        have e : Φ.map ((Join.inclLeft T RelPt.{u}).map f) ≫ Φ.map (Join.edge t relPt) =
            Φ.map (Join.edge s relPt) := (Φ.map_comp _ _).symm
        change j.map (Y.map f) ≫ eqToHom (ho t) ≫ Φ.map (Join.edge t relPt) =
          eqToHom (ho s) ≫ Φ.map (Join.edge s relPt)
        rw [hf f, ← e]
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)) }
  refine ⟨L, rfl, Functor.hext ?_ ?_⟩
  · rintro (x | ⟨⟨⟩⟩)
    exacts [ho x, rfl]
  · rintro (x | ⟨⟨⟩⟩) (y | ⟨⟨⟩⟩) f
    exacts [(Functor.hcongr_hom h f.down).symm, eqToHom_comp_heq _ _, PEmpty.elim f,
      heq_of_eq (Φ.map_id (Join.right relPt)).symm]

private theorem relJoinFunctor_injective (L L' : T ⥤ CostructuredArrow j d)
    (h : L ⋙ CostructuredArrow.proj j d = L' ⋙ CostructuredArrow.proj j d)
    (h' : relJoinFunctor L = relJoinFunctor L') : L = L' := by
  have key (x y : CostructuredArrow j d) (h : x.left = y.left) (h' : HEq x.hom y.hom) : x = y := by
    obtain ⟨x, ⟨⟨⟩⟩, f⟩ := x
    obtain ⟨y, ⟨⟨⟩⟩, g⟩ := y
    obtain rfl : x = y := h
    obtain rfl := eq_of_heq h'
    rfl
  have ho (t : T) : L.obj t = L'.obj t := key _ _ (Functor.congr_obj h t)
    (Functor.hcongr_hom h' (Join.edge t relPt : (Join.left t : Join T RelPt.{u}) ⟶ Join.right relPt))
  refine CategoryTheory.Functor.ext ho fun s t f ↦ CostructuredArrow.hom_ext _ _ ?_
  simpa using Functor.congr_hom h f

variable {P : ObjectProperty (nerve D).HomotopyCategory}

def relToLink (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    nerve T ⟶ commaLink P (nerveVertex d) :=
  pullback.lift ((simplicialOvercategoryHomEquiv _ _).symm ⟨relCostructuredCone L,
      (inr_relCostructuredCone L).trans (SSet.yonedaEquiv_symm_zero _).symm⟩)
    (nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ nerveToFullSubcategory P) (by
      rw [Category.assoc, nerveToFullSubcategory_ι]
      refine (simplicialOvercategoryProjection_homEquiv _ _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact inl_relCostructuredCone _)

theorem relToLink_evaluation (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    simplicialJoinBifunctor.map (relToLink L ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      linkEvaluation (fullSubcategory (nerve D) P).ι _ = relCostructuredCone L := by
  rw [linkEvaluation_on_probe, relToLink, pullback.lift_fst, Equiv.apply_symm_apply]

theorem relToLink_projection (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    relToLink L ≫ linkProjection (fullSubcategory (nerve D) P).ι _ =
      nerveMap (L ⋙ CostructuredArrow.proj _ _) ≫ nerveToFullSubcategory P :=
  pullback.lift_snd _ _ _

private theorem relLink_ext {K : SSet.{u}} {f g : K ⟶ commaLink P (nerveVertex d)}
    (h : simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        linkEvaluation (fullSubcategory (nerve D) P).ι _ =
      simplicialJoinBifunctor.map (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        linkEvaluation (fullSubcategory (nerve D) P).ι _)
    (h' : f ≫ linkProjection (fullSubcategory (nerve D) P).ι _ =
      g ≫ linkProjection (fullSubcategory (nerve D) P).ι _) : f = g := by
  refine pullback.hom_ext ((simplicialOvercategoryHomEquiv _ _).injective (Subtype.ext ?_)) h'
  rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe, h]

theorem nerveMap_relToLink (M : T' ⥤ T) (L : T ⥤ CostructuredArrow (objectsOf P).ι d) :
    nerveMap M ≫ relToLink L = relToLink (M ⋙ L) := by
  refine relLink_ext ?_ ?_
  · rw [relToLink_evaluation, ← map_relCostructuredCone, ← relToLink_evaluation L, ← Category.assoc,
      ← Functor.map_comp]
    congr 2
  · rw [Category.assoc, relToLink_projection, relToLink_projection]
    rfl

private theorem relToLink_surjective (z : nerve T ⟶ commaLink P (nerveVertex d)) :
    ∃ L, relToLink L = z := by
  let i := (fullSubcategory (nerve D) P).ι
  let y := z ≫ linkProjection i _
  let Y := nerveFunctorPreimage (y ≫ inv (nerveToFullSubcategory P))
  have hY : nerveMap Y ≫ nerveToFullSubcategory P = y := by
    rw [nerveMap_nerveFunctorPreimage, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨Φ, hΦ⟩ := relJoinPt_surjective
    (simplicialJoinBifunctor.map (z ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ linkEvaluation i _)
  have h : Join.inclLeft _ _ ⋙ Φ = Y ⋙ (objectsOf P).ι := by
    refine nerveMap_ext_rel ?_
    change nerveMap (Join.inclLeft _ _) ≫ nerveMap Φ = nerveMap Y ≫ nerveMap (objectsOf P).ι
    rw [← inl_relJoinPt, Category.assoc, hΦ, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, linkEvaluation_inl, ← nerveToFullSubcategory_ι]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ i) hY.symm).trans (Category.assoc _ _ _))
  have h' : Φ.obj (Join.right relPt) = d := by
    have h := congrArg (· ≫ nerveMap Φ) (inr_relJoinPt (T := T))
    rw [Category.assoc, hΦ, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      linkEvaluation_inr, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h'
    exact (congrArg (fun x : ComposableArrows D 0 ↦ x.obj 0) h').symm
  obtain ⟨L, hL, hL'⟩ := relJoinFunctor_surjective Y Φ h h'
  refine ⟨L, relLink_ext ?_ ?_⟩
  · rw [relToLink_evaluation, relCostructuredCone, hL', hΦ]
  · rw [relToLink_projection, hL, hY]

private theorem relToLink_injective {L L' : T ⥤ CostructuredArrow (objectsOf P).ι d}
    (h : relToLink L = relToLink L') : L = L' := by
  refine relJoinFunctor_injective _ _ (nerveMap_ext_rel
    ((cancel_mono (nerveToFullSubcategory P)).1 ?_))
    (nerveMap_ext_rel ((cancel_epi (relJoinPt T)).1 ?_))
  · rw [← relToLink_projection, ← relToLink_projection, h]
  · exact (relToLink_evaluation L).symm.trans (h ▸ relToLink_evaluation L')

instance isIso_relToLink_id : IsIso (relToLink (P := P) (d := d) (𝟭 (CostructuredArrow (objectsOf P).ι d))) := by
  have key (T : Type u) [SmallCategory T] : Function.Bijective
      (fun w : nerve T ⟶ nerve (CostructuredArrow (objectsOf P).ι d) ↦ w ≫ relToLink (P := P) (d := d) (𝟭 _)) := by
    have e (w : nerve T ⟶ nerve (CostructuredArrow (objectsOf P).ι d)) :
        w ≫ relToLink (P := P) (d := d) (𝟭 _) = relToLink (nerveFunctorPreimage w) := by
      conv_lhs => rw [← nerveMap_nerveFunctorPreimage w, nerveMap_relToLink]
      rfl
    refine ⟨fun w w' h ↦ ?_, fun z ↦ ?_⟩
    · dsimp only at h
      rw [e, e] at h
      rw [← nerveMap_nerveFunctorPreimage w, relToLink_injective h, nerveMap_nerveFunctorPreimage]
    · obtain ⟨L, rfl⟩ := relToLink_surjective z
      exact ⟨nerveMap L, nerveMap_relToLink L (𝟭 _)⟩
  refine isIso_of_bijective_comp _ fun n ↦ ?_
  let e := SSet.stdSimplex.isoNerve.{u} n
  have hb := key (ULift.{u} (Fin (n + 1)))
  refine ⟨fun w w' h ↦ (cancel_epi e.inv).1 (hb.1 ?_), fun z ↦ ?_⟩
  · dsimp only at h ⊢
    rw [Category.assoc, h, Category.assoc]
  · obtain ⟨w, hw⟩ := hb.2 (e.inv ≫ z)
    refine ⟨e.hom ≫ w, ?_⟩
    dsimp only at hw ⊢
    rw [Category.assoc, hw, Iso.hom_inv_id_assoc]

theorem isCofinal_relToLink {L : T ⥤ CostructuredArrow (objectsOf P).ι d}
    (h : IsCofinal (nerveMap L)) : IsCofinal (relToLink L) := by
  have e : relToLink L = nerveMap L ≫ relToLink (P := P) (d := d) (𝟭 _) :=
    (nerveMap_relToLink L (𝟭 _)).symm
  rw [e]
  exact h.comp (isCofinal_of_isIso _)

theorem isCofinal_nerveMap_of_hasInitialFactorizations
    {L : T ⥤ CostructuredArrow (objectsOf P).ι d} (hL : HasInitialFactorizations P L) :
    IsCofinal (nerveMap L) := by
  refine (isCofinal_nerveMap_iff _).2 fun X ↦ ?_
  obtain ⟨⟨x, hx⟩, ⟨⟨⟩⟩, f⟩ := X
  obtain ⟨t, g, hg, hu⟩ := hL x hx f
  have key (Y : StructuredArrow (⟨⟨x, hx⟩, ⟨⟨⟩⟩, f⟩ : CostructuredArrow (objectsOf P).ι d) L) :=
    hu Y.right Y.hom.left.hom (CostructuredArrow.w Y.hom)
  refine isWeaklyContractible_nerve_of_isInitial
    (c := StructuredArrow.mk (Y := t) (CostructuredArrow.homMk (ObjectProperty.homMk g) hg))
    (IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk (key Y).exists.choose
      (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (key Y).exists.choose_spec)))
      fun Y m ↦ StructuredArrow.hom_ext _ _ ((key Y).unique ?_ (key Y).exists.choose_spec))
  exact congrArg (fun z ↦ z.left.hom) (StructuredArrow.w m)

theorem isCofinal_relToLink_of_hasInitialFactorizations
    (L : T ⥤ CostructuredArrow (objectsOf P).ι d) (hL : HasInitialFactorizations P L) :
    IsCofinal (relToLink L) :=
  isCofinal_relToLink (isCofinal_nerveMap_of_hasInitialFactorizations hL)

end CommaLinkHelpers

/-! ### Initial factorizations and cofinality for `phiFunctor` -/

section FiberOneCofinality

variable {Tens : Type u} [SmallCategory Tens]
  {eObj : Tens ≃ TensObj.{u}}
  {eHom : ∀ x y : Tens, (x ⟶ y) ≃ TensHom (eObj x) (eObj y)}
  {hid : ∀ x : Tens, (eHom x x (𝟙 x)).1 = ((𝟙 (eObj x).1, fun a b ↦ a = b), 𝟙 ⦋(eObj x).2.1⦌)}
  {hcomp : ∀ {x y z : Tens} (f : x ⟶ y) (g : y ⟶ z),
    (eHom x z (f ≫ g)).1 =
      (((eHom x y f).1.1.1 ≫ (eHom y z g).1.1.1,
        fun a b ↦ ∃ p q, (eHom x y f).1.1.1.toFun (some a) = some p ∧
          (eHom x y f).1.1.1.toFun (some b) = some q ∧
          (eHom y z g).1.1.2 p q ∧ (p = q → (eHom x y f).1.1.2 a b)),
       (eHom y z g).1.2 ≫ (eHom x y f).1.2)}

private theorem delta1ToDeltaOp_map_zero_one {v w : ULift.{u} (Fin 2)} (h : v ⟶ w)
    (hv : v = ⟨0⟩) (hw : w = ⟨1⟩) :
    delta1ToDeltaOp.map h =
      eqToHom (by simp [delta1ToDeltaOp, hv]) ≫ AsSmall.up.map d1Map.op ≫
        eqToHom (by simp [delta1ToDeltaOp, hw]) := by
  subst hv hw; simp [delta1ToDeltaOp]; exact (Category.id_comp _).symm

private theorem tensHom_lam_eq_d1Map {a b : ℕ} (ha : a = 2) (hb : b = 1)
    {lam : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌}
    (h : AsSmall.up.map lam.op ≫ eqToHom (by simp [hb]) =
      eqToHom (by simp [ha]) ≫ AsSmall.up.map d1Map.op) (z : Fin (b + 1)) :
    lam.toOrderHom z = Fin.cast (by dsimp; omega) (d1Map.toOrderHom (Fin.cast (by dsimp; omega) z)) := by
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  have hlam : lam = d1Map :=
    congrArg (fun m : AsSmall.up.obj (op ⦋2⦌) ⟶ AsSmall.up.obj (op ⦋1⦌) ↦ (AsSmall.down.map m).unop) h
  rw [hlam]; rfl

private theorem eqToHom_simplex_val {a b : ℕ} (h : a = b) (z : Fin (a + 1)) :
    ((eqToHom (congrArg SimplexCategory.mk h) : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌).toOrderHom z).val = z.val := by
  subst h; rfl

private theorem phiObjTens_fst_of_some_eq
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)
    {j : Fin (eObj Y.obj).1.arity} {t : Fin (blockLen Y hY q j)}
    {u : ULift.{u} (Fin (phiObjTens Y hY q).1.arity)}
    (h : (some ⟨finSigmaFinEquiv ⟨j, t⟩⟩ : Option (ULift.{u} (Fin (phiObjTens Y hY q).1.arity))) = some u) :
    (finSigmaFinEquiv.symm u.down).1 = j := by
  have h' := congrArg ULift.down (Option.some.inj h)
  rw [← h', Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q))]


section InitFact

private theorem init_hXk (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) :
    (eObj X.obj).2.1 = 2 := by
  have := X.deg_nat; simp [hX] at this; exact this

private theorem init_hYk (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    (eObj Y.obj).2.1 = 1 := by
  have := Y.deg_nat; simp [hY] at this; exact this

private def initXC₁ (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩)
    (i : ULift.{u} (Fin (eObj X.obj).1.arity)) : Fin 3 :=
  Fin.cast (by have := init_hXk X hX; omega) ((eObj X.obj).2.2.1.1 i)

private def initXC₂ (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩)
    (i : ULift.{u} (Fin (eObj X.obj).1.arity)) : Fin 3 :=
  Fin.cast (by have := init_hXk X hX; omega) ((eObj X.obj).2.2.1.2 i)

private theorem init_hxValid (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩)
    (i : ULift.{u} (Fin (eObj X.obj).1.arity)) :
    initXC₁ X hX i ≤ initXC₂ X hX i ∧
      (initXC₂ X hX i).val ≤ (initXC₁ X hX i).val + 1 := by
  have h := (eObj X.obj).2.2.2 i
  exact ⟨Fin.le_def.2 (Fin.le_def.1 h.1), h.2⟩


private theorem xC₂_eq_two_of_ne_zero_not_mid {a b : Fin 3} (hle : a ≤ b)
    (hstep : b.val ≤ a.val + 1) (hne0 : a ≠ 0) (hnot11 : ¬ (a = 1 ∧ b = 1)) : b = 2 := by
  have := a.isLt; have := b.isLt; have := Fin.le_def.1 hle
  have ha0 : a.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
  have h11 : ¬ (a.val = 1 ∧ b.val = 1) := fun ⟨h1, h2⟩ ↦ hnot11 ⟨Fin.ext h1, Fin.ext h2⟩
  exact Fin.ext (by omega)

private theorem init_hlam
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    ∀ z : Fin ((eObj Y.obj).2.1 + 1),
      (eHom X.obj Y.obj f.1.1).1.2.toOrderHom z =
        Fin.cast (by have := init_hXk X hX; dsimp; omega)
          (d1Map.toOrderHom (Fin.cast (by have := init_hYk Y hY; dsimp; omega) z)) := by
  have hX0 : X.fiber = ⟨0⟩ := hX
  have hXk := init_hXk X hX
  have hYk := init_hYk Y hY
  let tf := eHom X.obj Y.obj f.1.1
  intro z
  have hYdeg : AsSmall.up.obj (op ⦋(eObj Y.obj).2.1⦌) = delta1ToDeltaOp.obj Y.fiber := Y.deg
  have hXdeg : AsSmall.up.obj (op ⦋(eObj X.obj).2.1⦌) = delta1ToDeltaOp.obj X.fiber := X.deg
  have hlam' : AsSmall.up.map tf.1.2.op ≫ eqToHom hYdeg =
      eqToHom hXdeg ≫ delta1ToDeltaOp.map f.1.2 := f.2
  rw [delta1ToDeltaOp_map_zero_one f.1.2 hX0 hY] at hlam'
  have hEq : AsSmall.up.map tf.1.2.op ≫ eqToHom (by simp [hYk]) =
      eqToHom (by simp [hXk]) ≫ AsSmall.up.map d1Map.op := by
    have h1 := congrArg (· ≫ eqToHom (by simp [delta1ToDeltaOp, hY] :
        delta1ToDeltaOp.obj Y.fiber = AsSmall.up.obj (op ⦋1⦌))) hlam'
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id] at h1
    exact h1
  exact tensHom_lam_eq_d1Map hXk hYk hEq z

private theorem init_hfiber_mono
    (Y : TensSuccCat Tens eObj eHom hid hcomp)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    ∀ (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) (a b : ULift.{u} (Fin (eObj X.obj).1.arity)),
      (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some a) = some j →
      (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some b) = some j →
      (eHom X.obj Y.obj f.1.1).1.1.2 a b → a ≠ b →
      (initXC₂ X hX a).val ≤ (initXC₁ X hX b).val := by
  classical
  let tf := eHom X.obj Y.obj f.1.1
  let α := tf.1.1.1
  let le := tf.1.1.2
  have htf := tf.2
  let xC₁ := initXC₁ X hX
  let xC₂ := initXC₂ X hX
  have hxValid : ∀ i, xC₁ i ≤ xC₂ i ∧ (xC₂ i).val ≤ (xC₁ i).val + 1 := init_hxValid X hX
  intro j a b ha hb hle hne
  let S (a b : ULift.{u} (Fin (eObj X.obj).1.arity)) : Finset (Fin (eObj X.obj).1.arity) :=
    Finset.univ.filter fun c ↦ α.toFun (some ⟨c⟩) = some j ∧ le a ⟨c⟩ ∧ le ⟨c⟩ b
  suffices ∀ n a b, (S a b).card = n → α.toFun (some a) = some j →
      α.toFun (some b) = some j → le a b → a ≠ b → (xC₂ a).val ≤ (xC₁ b).val from
    this (S a b).card a b rfl ha hb hle hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hcard ha hb hle hne
    by_cases hmid : ∃ c : ULift.{u} (Fin (eObj X.obj).1.arity),
        α.toFun (some c) = some j ∧ le a c ∧ le c b ∧ c ≠ a ∧ c ≠ b
    · obtain ⟨c, hc, hac, hcb, hca, hcb'⟩ := hmid
      have hlt1 : (S a c).card < n := by
        rw [← hcard]; apply Finset.card_lt_card; rw [Finset.ssubset_iff_of_subset]
        · refine ⟨b.down, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, hle, htf.1.2.1 b j hb⟩,
            fun h ↦ ?_⟩
          have h' := (Finset.mem_filter.1 h).2
          exact hcb' (htf.1.2.2.2.1 c b hcb h'.2.2)
        · intro d hd; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          exact ⟨hd.1, hd.2.1, htf.1.2.2.1 ⟨d⟩ c b hd.2.2 hcb⟩
      have hlt2 : (S c b).card < n := by
        rw [← hcard]; apply Finset.card_lt_card; rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a.down, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, htf.1.2.1 a j ha, hle⟩,
            fun h ↦ ?_⟩
          have h' := (Finset.mem_filter.1 h).2
          exact hca (htf.1.2.2.2.1 c a h'.2.1 hac)
        · intro d hd; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          exact ⟨hd.1, htf.1.2.2.1 a c ⟨d⟩ hac hd.2.1, hd.2.2⟩
      have h1 := ih _ hlt1 a c rfl ha hc hac hca.symm
      have h2 := ih _ hlt2 c b rfl hc hb hcb hcb'
      have h3 := Fin.le_def.1 (hxValid c).1
      omega
    · have hcons := (htf.2 j).2.2.2 a b ha hb hle hne fun c hc hac hcb ↦ by
        by_contra h; push Not at h; exact hmid ⟨c, hc, hac, hcb, h.1, h.2⟩
      have : (xC₂ a).val = (xC₁ b).val := by
        change ((eObj X.obj).2.2.1.2 a).val = ((eObj X.obj).2.2.1.1 b).val
        rw [hcons]
      omega

private theorem init_exists_min_max
    (Y : TensSuccCat Tens eObj eHom hid hcomp)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (f : X ⟶ Y) :
    ∀ (j : ULift.{u} (Fin (eObj Y.obj).1.arity))
      (S : Finset (Fin (eObj X.obj).1.arity)), S.Nonempty →
      (∀ a ∈ S, (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some ⟨a⟩) = some j) →
      (∃ i₀ ∈ S, ∀ a ∈ S, (eHom X.obj Y.obj f.1.1).1.1.2 ⟨i₀⟩ ⟨a⟩) ∧
      (∃ i₁ ∈ S, ∀ a ∈ S, (eHom X.obj Y.obj f.1.1).1.1.2 ⟨a⟩ ⟨i₁⟩) := by
  classical
  let tf := eHom X.obj Y.obj f.1.1
  let α := tf.1.1.1
  let le := tf.1.1.2
  have htf := tf.2
  intro j S hne hS
  induction S using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hS' : ∀ b ∈ s, α.toFun (some ⟨b⟩) = some j := fun b hb ↦ hS b (Finset.mem_insert_of_mem hb)
      obtain ⟨⟨m₀, hm0, hmin⟩, ⟨m₁, hm1, hmax⟩⟩ := ih hs hS'
      have haα : α.toFun (some ⟨a⟩) = some j := hS a (Finset.mem_insert_self _ _)
      constructor
      · rcases htf.1.2.2.2.2 ⟨a⟩ ⟨m₀⟩ j haα (hS' m₀ hm0) with h | h
        · refine ⟨a, Finset.mem_insert_self _ _, fun b hb ↦ ?_⟩
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact htf.1.2.1 ⟨b⟩ j haα
          · exact htf.1.2.2.1 ⟨a⟩ ⟨m₀⟩ ⟨b⟩ h (hmin b hb')
        · refine ⟨m₀, Finset.mem_insert_of_mem hm0, fun b hb ↦ ?_⟩
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact h
          · exact hmin b hb'
      · rcases htf.1.2.2.2.2 ⟨a⟩ ⟨m₁⟩ j haα (hS' m₁ hm1) with h | h
        · refine ⟨m₁, Finset.mem_insert_of_mem hm1, fun b hb ↦ ?_⟩
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact h
          · exact hmax b hb'
        · refine ⟨a, Finset.mem_insert_self _ _, fun b hb ↦ ?_⟩
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact htf.1.2.1 ⟨b⟩ j haα
          · exact htf.1.2.2.1 ⟨b⟩ ⟨m₁⟩ ⟨a⟩ (hmax b hb') h
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      have haα : α.toFun (some ⟨a⟩) = some j := hS a (Finset.mem_insert_self _ _)
      exact ⟨⟨a, Finset.mem_singleton_self a, fun b hb ↦ by
          rw [Finset.mem_singleton.1 hb]; exact htf.1.2.1 ⟨a⟩ j haα⟩,
        ⟨a, Finset.mem_singleton_self a, fun b hb ↦ by
          rw [Finset.mem_singleton.1 hb]; exact htf.1.2.1 ⟨a⟩ j haα⟩⟩

private theorem init_hm_has_01_12
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (j : MCoords Y hY) :
    (∃ i, (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some i) = some j.1 ∧
      initXC₁ X hX i = 0 ∧ initXC₂ X hX i = 1) ∧
    (∃ i, (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some i) = some j.1 ∧
      initXC₁ X hX i = 1 ∧ initXC₂ X hX i = 2) := by
  classical
  let tf := eHom X.obj Y.obj f.1.1
  let α := tf.1.1.1
  let le := tf.1.1.2
  have htf := tf.2
  let xC₁ := initXC₁ X hX
  let xC₂ := initXC₂ X hX
  have hxValid : ∀ i, xC₁ i ≤ xC₂ i ∧ (xC₂ i).val ≤ (xC₁ i).val + 1 := init_hxValid X hX
  have hlam := init_hlam Y hY X hX f
  have exists_min_max := init_exists_min_max Y X f
  have hm_nonempty (j : MCoords Y hY) : ∃ i, α.toFun (some i) = some j.1 := by
    by_contra hemp; push Not at hemp
    have heq := (htf.2 j.1).1 hemp
    rw [hlam, hlam] at heq
    have h1 : d1Map.toOrderHom (yC₁ Y hY j.1) = d1Map.toOrderHom (yC₂ Y hY j.1) :=
      Fin.ext (by simpa [yC₁, yC₂] using congrArg Fin.val heq)
    have hne := j.2; have hle := yC_le Y hY j.1
    generalize ha : yC₁ Y hY j.1 = a at h1 hne hle
    generalize hb : yC₂ Y hY j.1 = b at h1 hne hle
    fin_cases a <;> fin_cases b <;> simp_all [d1Map]
    exact absurd h1 (by decide)
  have hm_has_01_12 (j : MCoords Y hY) :
      (∃ i, α.toFun (some i) = some j.1 ∧ xC₁ i = 0 ∧ xC₂ i = 1) ∧
      (∃ i, α.toFun (some i) = some j.1 ∧ xC₁ i = 1 ∧ xC₂ i = 2) := by
    let F : Finset (Fin (eObj X.obj).1.arity) :=
      Finset.univ.filter fun a ↦ α.toFun (some ⟨a⟩) = some j.1
    obtain ⟨i_any, hi_any⟩ := hm_nonempty j
    have hFne : F.Nonempty := ⟨i_any.down, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi_any⟩⟩
    obtain ⟨⟨i₀, hi0F, hmin⟩, ⟨i₁, hi1F, hmax⟩⟩ :=
      exists_min_max j.1 F hFne (fun a ha ↦ (Finset.mem_filter.1 ha).2)
    have hi0α : α.toFun (some ⟨i₀⟩) = some j.1 := (Finset.mem_filter.1 hi0F).2
    have hi1α : α.toFun (some ⟨i₁⟩) = some j.1 := (Finset.mem_filter.1 hi1F).2
    have h01 : yC₁ Y hY j.1 = 0 ∧ yC₂ Y hY j.1 = 1 := by
      have hne := j.2; have hle := yC_le Y hY j.1
      generalize ha : yC₁ Y hY j.1 = a at hne hle
      generalize hb : yC₂ Y hY j.1 = b at hne hle
      fin_cases a <;> fin_cases b <;> simp_all
    have hx0 : xC₁ ⟨i₀⟩ = 0 := by
      have h := (htf.2 j.1).2.1 ⟨i₀⟩ hi0α (fun a ha ↦ hmin a.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))
      rw [hlam] at h
      have h' : (d1Map.toOrderHom (yC₁ Y hY j.1)).val = (xC₁ ⟨i₀⟩).val := by
        simpa [xC₁, initXC₁, yC₁] using congrArg Fin.val h
      rw [h01.1] at h'; exact Fin.ext h'.symm
    have hx1 : xC₂ ⟨i₁⟩ = 2 := by
      have h := (htf.2 j.1).2.2.1 ⟨i₁⟩ hi1α (fun a ha ↦ hmax a.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))
      rw [hlam] at h
      have h' : (d1Map.toOrderHom (yC₂ Y hY j.1)).val = (xC₂ ⟨i₁⟩).val := by
        simpa [xC₂, initXC₂, yC₂] using congrArg Fin.val h
      rw [h01.2] at h'; exact Fin.ext h'.symm
    constructor
    · -- Maximum element of F with `xC₁ = 0` must have `xC₂ = 1`.
      let S0 := F.filter fun a ↦ xC₁ ⟨a⟩ = 0
      have hS0ne : S0.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi0F, hx0⟩⟩
      obtain ⟨-, ⟨m, hmS, hmmax⟩⟩ := exists_min_max j.1 S0 hS0ne
        (fun a ha ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2)
      have hmα : α.toFun (some ⟨m⟩) = some j.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hmS).1).2
      have hmc1 : xC₁ ⟨m⟩ = 0 := (Finset.mem_filter.1 hmS).2
      refine ⟨⟨m⟩, hmα, hmc1, ?_⟩
      by_contra hne1
      have hmc2 : xC₂ ⟨m⟩ = 0 := by
        have hv := hxValid ⟨m⟩
        generalize h1 : xC₁ ⟨m⟩ = a at hv hmc1
        generalize h2 : xC₂ ⟨m⟩ = b at hv hne1
        subst hmc1; fin_cases b <;> simp_all
      let Sgt := F.filter fun a ↦ le ⟨m⟩ ⟨a⟩ ∧ a ≠ m
      obtain ⟨⟨nxt, hnxtS, hnxtMin⟩, -⟩ := exists_min_max j.1 Sgt
        ⟨i₁, Finset.mem_filter.2 ⟨hi1F, hmax m (Finset.mem_filter.1 hmS).1, fun heq ↦ by
          subst heq; rw [hx1] at hmc2; cases hmc2⟩⟩
        (fun a ha ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2)
      have hnxtα : α.toFun (some ⟨nxt⟩) = some j.1 :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hnxtS).1).2
      have hnxtLe : le ⟨m⟩ ⟨nxt⟩ := (Finset.mem_filter.1 hnxtS).2.1
      have hnxtNe : (⟨m⟩ : ULift.{u} (Fin (eObj X.obj).1.arity)) ≠ ⟨nxt⟩ :=
        fun h ↦ (Finset.mem_filter.1 hnxtS).2.2 (congrArg ULift.down h).symm
      have hcons := (htf.2 j.1).2.2.2 ⟨m⟩ ⟨nxt⟩ hmα hnxtα hnxtLe hnxtNe fun a ha hma han ↦ by
        by_cases ham : a = ⟨m⟩
        · exact Or.inl ham
        · right
          have haS : a.down ∈ Sgt := Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, hma, fun h ↦ ham (ULift.ext h)⟩
          exact htf.1.2.2.2.1 a ⟨nxt⟩ han (hnxtMin a.down haS)
      have hnxtc1 : xC₁ ⟨nxt⟩ = 0 := by
        have h : (xC₂ ⟨m⟩).val = (xC₁ ⟨nxt⟩).val := by
          change ((eObj X.obj).2.2.1.2 ⟨m⟩).val = ((eObj X.obj).2.2.1.1 ⟨nxt⟩).val
          rw [hcons]
        ext; rw [← h, hmc2]
      have hnxtS0 : nxt ∈ S0 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hnxtS).1, hnxtc1⟩
      exact hnxtNe (htf.1.2.2.2.1 ⟨m⟩ ⟨nxt⟩ hnxtLe (hmmax nxt hnxtS0))
    · -- Minimum element of F with `xC₂ = 2` must have `xC₁ = 1`.
      let S2 := F.filter fun a ↦ xC₂ ⟨a⟩ = 2
      have hS2ne : S2.Nonempty := ⟨i₁, Finset.mem_filter.2 ⟨hi1F, hx1⟩⟩
      obtain ⟨⟨m, hmS, hmmin⟩, -⟩ := exists_min_max j.1 S2 hS2ne
        (fun a ha ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2)
      have hmα : α.toFun (some ⟨m⟩) = some j.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hmS).1).2
      have hmc2 : xC₂ ⟨m⟩ = 2 := (Finset.mem_filter.1 hmS).2
      refine ⟨⟨m⟩, hmα, ?_, hmc2⟩
      by_contra hne1
      have hmc1 : xC₁ ⟨m⟩ = 2 := by
        have hv := hxValid ⟨m⟩
        generalize h1 : xC₁ ⟨m⟩ = a at hv hne1
        generalize h2 : xC₂ ⟨m⟩ = b at hv hmc2
        subst hmc2; fin_cases a <;> simp_all
      let Slt := F.filter fun a ↦ le ⟨a⟩ ⟨m⟩ ∧ a ≠ m
      obtain ⟨-, ⟨prv, hprvS, hprvMax⟩⟩ := exists_min_max j.1 Slt
        ⟨i₀, Finset.mem_filter.2 ⟨hi0F, hmin m (Finset.mem_filter.1 hmS).1, fun heq ↦ by
          subst heq; rw [hx0] at hmc1; cases hmc1⟩⟩
        (fun a ha ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2)
      have hprvα : α.toFun (some ⟨prv⟩) = some j.1 :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hprvS).1).2
      have hprvLe : le ⟨prv⟩ ⟨m⟩ := (Finset.mem_filter.1 hprvS).2.1
      have hprvNe : (⟨prv⟩ : ULift.{u} (Fin (eObj X.obj).1.arity)) ≠ ⟨m⟩ :=
        fun h ↦ (Finset.mem_filter.1 hprvS).2.2 (congrArg ULift.down h)
      have hcons := (htf.2 j.1).2.2.2 ⟨prv⟩ ⟨m⟩ hprvα hmα hprvLe hprvNe fun a ha hpa ham ↦ by
        by_cases ham' : a = ⟨m⟩
        · exact Or.inr ham'
        · left
          have haS : a.down ∈ Slt := Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, ham, fun h ↦ ham' (ULift.ext h)⟩
          exact (htf.1.2.2.2.1 ⟨prv⟩ a hpa (hprvMax a.down haS)).symm
      have hprvc2 : xC₂ ⟨prv⟩ = 2 := by
        have h : (xC₂ ⟨prv⟩).val = (xC₁ ⟨m⟩).val := by
          change ((eObj X.obj).2.2.1.2 ⟨prv⟩).val = ((eObj X.obj).2.2.1.1 ⟨m⟩).val
          rw [hcons]
        ext; rw [h, hmc1]
      have hprvS2 : prv ∈ S2 := Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hprvS).1, hprvc2⟩
      exact hprvNe (htf.1.2.2.2.1 ⟨prv⟩ ⟨m⟩ hprvLe (hmmin prv hprvS2))
  exact hm_has_01_12 j

open Classical in
private def initMidSet
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (j : MCoords Y hY) : Finset (Fin (eObj X.obj).1.arity) :=
  Finset.univ.filter fun i ↦
    (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some ⟨i⟩) = some j.1 ∧
    initXC₁ X hX ⟨i⟩ = 1 ∧
    initXC₂ X hX ⟨i⟩ = 1

private def initQ₀
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ :=
  fun j ↦ AsSmall.up.obj (op ⦋(initMidSet Y hY X hX f j).card⦌)

open Classical in
private def initMidRank
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (j : MCoords Y hY) (i : ULift.{u} (Fin (eObj X.obj).1.arity)) : ℕ :=
  (Finset.univ.filter fun a : Fin (eObj X.obj).1.arity ↦
    a ∈ initMidSet Y hY X hX f j ∧
    (eHom X.obj Y.obj f.1.1).1.1.2 ⟨a⟩ i ∧ ⟨a⟩ ≠ i).card

private theorem init_hmidRank_lt
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (j : MCoords Y hY) (i : ULift.{u} (Fin (eObj X.obj).1.arity))
    (hi : i.down ∈ initMidSet Y hY X hX f j) :
    initMidRank Y hY X hX f j i <
      (initMidSet Y hY X hX f j).card := by
  classical
  dsimp only [initMidRank]
  apply Finset.card_lt_card; rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i.down, hi, by simp⟩
  · intro a ha; exact (Finset.mem_filter.1 ha).2.1

private theorem init_hmidRank_mono
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (jm : MCoords Y hY) (a b : ULift.{u} (Fin (eObj X.obj).1.arity))
    (ha : a.down ∈ initMidSet Y hY X hX f jm)
    (hb : b.down ∈ initMidSet Y hY X hX f jm)
    (hab : (eHom X.obj Y.obj f.1.1).1.1.2 a b) :
    initMidRank Y hY X hX f jm a ≤
      initMidRank Y hY X hX f jm b ∧
      (a ≠ b → initMidRank Y hY X hX f jm a <
        initMidRank Y hY X hX f jm b) := by
  classical
  have htf := (eHom X.obj Y.obj f.1.1).2
  dsimp only [initMidRank]
  constructor
  · apply Finset.card_le_card; intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨hc.1, htf.1.2.2.1 ⟨c⟩ a b hc.2.1 hab, fun heq ↦ ?_⟩
    subst heq; exact hc.2.2 (htf.1.2.2.2.1 a ⟨c⟩ hab hc.2.1).symm
  · intro hne
    apply Finset.card_lt_card; rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a.down, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, hab, hne⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨hc.1, htf.1.2.2.1 ⟨c⟩ a b hc.2.1 hab, fun heq ↦ ?_⟩
      subst heq; exact hc.2.2 (htf.1.2.2.2.1 a ⟨c⟩ hab hc.2.1).symm

private theorem init_hmidRank_bij
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (jm : MCoords Y hY) :
    ∀ r : Fin (initMidSet Y hY X hX f jm).card,
      ∃! a : Fin (eObj X.obj).1.arity,
        a ∈ initMidSet Y hY X hX f jm ∧
        initMidRank Y hY X hX f jm ⟨a⟩ = r.val := by
  classical
  have htf := (eHom X.obj Y.obj f.1.1).2
  let midSet := initMidSet Y hY X hX f
  let midRank := initMidRank Y hY X hX f
  have hmidRank_lt : ∀ j i, i.down ∈ midSet j → midRank j i < (midSet j).card :=
    init_hmidRank_lt Y hY X hX f
  have hmidRank_mono : ∀ jm a b, a.down ∈ midSet jm → b.down ∈ midSet jm →
      (eHom X.obj Y.obj f.1.1).1.1.2 a b →
      midRank jm a ≤ midRank jm b ∧ (a ≠ b → midRank jm a < midRank jm b) :=
    init_hmidRank_mono Y hY X hX f
  have hinj : ∀ a ∈ midSet jm, ∀ b ∈ midSet jm, midRank jm ⟨a⟩ = midRank jm ⟨b⟩ → a = b := by
    intro a ha b hb heq
    dsimp only [midSet, initMidSet] at ha hb
    have haα := (Finset.mem_filter.1 ha).2.1
    have hbα := (Finset.mem_filter.1 hb).2.1
    rcases htf.1.2.2.2.2 ⟨a⟩ ⟨b⟩ jm.1 haα hbα with hab | hba
    · by_contra hne
      have := (hmidRank_mono jm ⟨a⟩ ⟨b⟩ ha hb hab).2 (fun h ↦ hne (congrArg ULift.down h))
      omega
    · by_contra hne
      have := (hmidRank_mono jm ⟨b⟩ ⟨a⟩ hb ha hba).2 (fun h ↦ hne (congrArg ULift.down h).symm)
      omega
  let fFin : { a // a ∈ midSet jm } → Fin (midSet jm).card :=
    fun a ↦ ⟨midRank jm ⟨a.1⟩, hmidRank_lt jm ⟨a.1⟩ a.2⟩
  have hfInj : Function.Injective fFin := fun a b h ↦
    Subtype.ext (hinj a.1 a.2 b.1 b.2 (congrArg Fin.val h))
  have hfBij : Function.Bijective fFin :=
    (Fintype.bijective_iff_injective_and_card fFin).2 ⟨hfInj, by simp⟩
  intro r
  obtain ⟨⟨a, ha⟩, hr⟩ := hfBij.2 r
  exact ⟨a, ⟨ha, congrArg Fin.val hr⟩, fun b ⟨hb, hrb⟩ ↦
    hinj b hb a ha (hrb.trans (congrArg Fin.val hr).symm)⟩

open Classical in
private def initMapEl
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (i : ULift.{u} (Fin (eObj X.obj).1.arity)) :
    Option (ULift.{u} (Fin (phiObjTens Y hY (initQ₀ Y hY X hX f)).1.arity)) :=
  match (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some i) with
  | none => none
  | some j =>
    if hm : yC₁ Y hY j ≠ yC₂ Y hY j then
      let jm : MCoords Y hY := ⟨j, hm⟩
      if initXC₁ X hX i = 0 then
        some ⟨finSigmaFinEquiv ⟨j.down, ⟨0, by simp [blockLen, hm]⟩⟩⟩
      else if hi : i.down ∈ initMidSet Y hY X hX f jm then
        some ⟨finSigmaFinEquiv ⟨j.down, ⟨initMidRank Y hY X hX f jm i + 1, by
          have hlt := init_hmidRank_lt Y hY X hX f jm i hi
          dsimp only [blockLen, initQ₀]; rw [dite_eq_left hm]
          change _ < (initMidSet Y hY X hX f jm).card + 2; omega⟩⟩⟩
      else
        some ⟨finSigmaFinEquiv ⟨j.down, ⟨(initMidSet Y hY X hX f jm).card + 1, by
          dsimp only [blockLen, initQ₀]; rw [dite_eq_left hm]
          change _ < (initMidSet Y hY X hX f jm).card + 2; omega⟩⟩⟩
    else
      some ⟨finSigmaFinEquiv ⟨j.down, ⟨0, by simp [blockLen, hm]⟩⟩⟩

private theorem initMapEl_of_none
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    {i : ULift.{u} (Fin (eObj X.obj).1.arity)}
    (h : (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some i) = none) :
    initMapEl Y hY X hX f i = none := by
  dsimp only [initMapEl]; rw [h]

private def initα₀
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    (eObj X.obj).1 ⟶ (phiObjTens Y hY (initQ₀ Y hY X hX f)).1 :=
  ⟨fun a ↦ a.bind (initMapEl Y hY X hX f), rfl⟩

private def initLe₀
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    ULift.{u} (Fin (eObj X.obj).1.arity) → ULift.{u} (Fin (eObj X.obj).1.arity) → Prop :=
  fun a b ↦ (eHom X.obj Y.obj f.1.1).1.1.2 a b ∧
    initMapEl Y hY X hX f a = initMapEl Y hY X hX f b

private def initLam₀
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    (⦋(phiObjTens Y hY (initQ₀ Y hY X hX f)).2.1⦌ : SimplexCategory) ⟶
      ⦋(eObj X.obj).2.1⦌ :=
  eqToHom (congrArg SimplexCategory.mk (init_hXk X hX).symm)

private theorem init_hnonm_const
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (j : ULift.{u} (Fin (eObj Y.obj).1.arity)) (hm : ¬ yC₁ Y hY j ≠ yC₂ Y hY j) :
    ∀ i, (eHom X.obj Y.obj f.1.1).1.1.1.toFun (some i) = some j →
      initXC₁ X hX i = d1Map.toOrderHom (yC₁ Y hY j) ∧
      initXC₂ X hX i = d1Map.toOrderHom (yC₂ Y hY j) := by
  classical
  let tf := eHom X.obj Y.obj f.1.1
  let α := tf.1.1.1
  let le := tf.1.1.2
  have htf := tf.2
  let xC₁ := initXC₁ X hX
  let xC₂ := initXC₂ X hX
  have hxValid : ∀ i, xC₁ i ≤ xC₂ i ∧ (xC₂ i).val ≤ (xC₁ i).val + 1 := init_hxValid X hX
  have hlam := init_hlam Y hY X hX f
  have hfiber_mono : ∀ j a b, α.toFun (some a) = some j → α.toFun (some b) = some j →
      le a b → a ≠ b → (xC₂ a).val ≤ (xC₁ b).val := init_hfiber_mono Y X hX f
  have exists_min_max := init_exists_min_max Y X f
  change ∀ i, α.toFun (some i) = some j →
    xC₁ i = d1Map.toOrderHom (yC₁ Y hY j) ∧ xC₂ i = d1Map.toOrderHom (yC₂ Y hY j)
  have hEq : yC₁ Y hY j = yC₂ Y hY j := Classical.not_not.1 hm
  let F : Finset (Fin (eObj X.obj).1.arity) :=
    Finset.univ.filter fun a ↦ α.toFun (some ⟨a⟩) = some j
  intro i hi
  obtain ⟨⟨i₀, hi0F, hmin⟩, ⟨i₁, hi1F, hmax⟩⟩ := exists_min_max j F
    ⟨i.down, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩ (fun a ha ↦ (Finset.mem_filter.1 ha).2)
  have hi0α := (Finset.mem_filter.1 hi0F).2
  have hi1α := (Finset.mem_filter.1 hi1F).2
  have hc1 : (xC₁ ⟨i₀⟩).val = (d1Map.toOrderHom (yC₁ Y hY j)).val := by
    have h := (htf.2 j).2.1 ⟨i₀⟩ hi0α (fun a ha ↦ hmin a.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))
    rw [hlam] at h; simpa [xC₁, initXC₁, yC₁] using (congrArg Fin.val h).symm
  have hc2 : (xC₂ ⟨i₁⟩).val = (d1Map.toOrderHom (yC₂ Y hY j)).val := by
    have h := (htf.2 j).2.2.1 ⟨i₁⟩ hi1α (fun a ha ↦ hmax a.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩))
    rw [hlam] at h; simpa [xC₂, initXC₂, yC₂] using (congrArg Fin.val h).symm
  have hle1 : (xC₁ ⟨i₀⟩).val ≤ (xC₁ i).val := by
    by_cases heq : ⟨i₀⟩ = i
    · rw [heq]
    · have := hfiber_mono j ⟨i₀⟩ i hi0α hi (hmin i.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) heq
      have := Fin.le_def.1 (hxValid ⟨i₀⟩).1; omega
  have hle2 : (xC₂ i).val ≤ (xC₂ ⟨i₁⟩).val := by
    by_cases heq : i = ⟨i₁⟩
    · rw [heq]
    · have := hfiber_mono j i ⟨i₁⟩ hi hi1α (hmax i.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)) heq
      have := Fin.le_def.1 (hxValid ⟨i₁⟩).1; omega
  have hv := Fin.le_def.1 (hxValid i).1
  rw [hEq] at hc1 ⊢
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem init_hgProp
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    tensHomProp (initα₀ Y hY X hX f)
      (initLe₀ Y hY X hX f)
      (initLam₀ Y hY X hX f) := by
  classical
  have hXk := init_hXk X hX
  let tf := eHom X.obj Y.obj f.1.1
  let α := tf.1.1.1
  let le := tf.1.1.2
  have htf := tf.2
  let xC₁ := initXC₁ X hX
  let xC₂ := initXC₂ X hX
  have hxValid : ∀ i, xC₁ i ≤ xC₂ i ∧ (xC₂ i).val ≤ (xC₁ i).val + 1 := init_hxValid X hX
  have hfiber_mono : ∀ j a b, α.toFun (some a) = some j → α.toFun (some b) = some j →
      le a b → a ≠ b → (xC₂ a).val ≤ (xC₁ b).val := init_hfiber_mono Y X hX f
  have hm_has_01_12 : ∀ j : MCoords Y hY,
      (∃ i, α.toFun (some i) = some j.1 ∧ xC₁ i = 0 ∧ xC₂ i = 1) ∧
      (∃ i, α.toFun (some i) = some j.1 ∧ xC₁ i = 1 ∧ xC₂ i = 2) :=
    init_hm_has_01_12 Y hY X hX f
  let midSet := initMidSet Y hY X hX f
  let q₀ := initQ₀ Y hY X hX f
  let midRank := initMidRank Y hY X hX f
  have hmidRank_lt : ∀ j i, i.down ∈ midSet j → midRank j i < (midSet j).card :=
    init_hmidRank_lt Y hY X hX f
  have hmidRank_mono : ∀ jm a b, a.down ∈ midSet jm → b.down ∈ midSet jm →
      (eHom X.obj Y.obj f.1.1).1.1.2 a b →
      midRank jm a ≤ midRank jm b ∧ (a ≠ b → midRank jm a < midRank jm b) :=
    init_hmidRank_mono Y hY X hX f
  have hmidRank_bij : ∀ (jm : MCoords Y hY) (r : Fin (midSet jm).card),
      ∃! a : Fin (eObj X.obj).1.arity, a ∈ midSet jm ∧ midRank jm ⟨a⟩ = r.val :=
    init_hmidRank_bij Y hY X hX f
  let mapEl := initMapEl Y hY X hX f
  let α₀ := initα₀ Y hY X hX f
  let le₀ := initLe₀ Y hY X hX f
  let lam₀ := initLam₀ Y hY X hX f
  have hnonm_const : ∀ (j : ULift.{u} (Fin (eObj Y.obj).1.arity)), ¬ yC₁ Y hY j ≠ yC₂ Y hY j →
      ∀ i, α.toFun (some i) = some j →
        xC₁ i = d1Map.toOrderHom (yC₁ Y hY j) ∧ xC₂ i = d1Map.toOrderHom (yC₂ Y hY j) :=
    init_hnonm_const Y hY X hX f
  have hlam₀ : ∀ z : Fin 3, (lam₀.toOrderHom z).val = z.val := fun z ↦
    eqToHom_simplex_val hXk.symm z
  have hmapEl_none : ∀ i, α.toFun (some i) = none → mapEl i = none :=
    fun _ h ↦ initMapEl_of_none Y hY X hX f h
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b ⟨hab, hmeq⟩
      obtain ⟨j, ha, hb⟩ := htf.1.1 a b hab
      have hma : ∃ u, mapEl a = some u := by
        dsimp only [mapEl, initMapEl]; rw [ha]; dsimp only; split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨u, hu⟩ := hma
      exact ⟨u, hu, hmeq.symm.trans hu⟩
    · intro a u hu
      have ha : ∃ j, α.toFun (some a) = some j := by
        change mapEl a = some u at hu
        cases hαa : α.toFun (some a) with
        | none => rw [hmapEl_none _ hαa] at hu; cases hu
        | some j => exact ⟨j, rfl⟩
      obtain ⟨j, hj⟩ := ha
      exact ⟨htf.1.2.1 a j hj, rfl⟩
    · intro a b c ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨htf.1.2.2.1 a b c h1 h3, h2.trans h4⟩
    · intro a b ⟨h1, _⟩ ⟨h2, _⟩; exact htf.1.2.2.2.1 a b h1 h2
    · intro a b u ha hb
      have hmapEl_fst (i : ULift.{u} (Fin (eObj X.obj).1.arity))
          (j₁ : ULift.{u} (Fin (eObj Y.obj).1.arity)) (v : ULift.{u} (Fin (phiObjTens Y hY q₀).1.arity))
          (h1 : α.toFun (some i) = some j₁) (h2 : mapEl i = some v) :
          (finSigmaFinEquiv.symm v.down).1 = j₁.down := by
        dsimp only [mapEl, initMapEl] at h2; rw [h1] at h2; dsimp only at h2
        by_cases hm : yC₁ Y hY j₁ ≠ yC₂ Y hY j₁
        · rw [dite_eq_left hm] at h2; split_ifs at h2
          all_goals exact phiObjTens_fst_of_some_eq Y hY q₀ h2
        · rw [dite_eq_right hm] at h2
          exact phiObjTens_fst_of_some_eq Y hY q₀ h2
      have hαeq : α.toFun (some a) = α.toFun (some b) := by
        have ha' : mapEl a = some u := ha
        have hb' : mapEl b = some u := hb
        cases h1 : α.toFun (some a) with
        | none => rw [hmapEl_none _ h1] at ha'; cases ha'
        | some j₁ =>
          cases h2 : α.toFun (some b) with
          | none => rw [hmapEl_none _ h2] at hb'; cases hb'
          | some j₂ =>
            have hu1 := hmapEl_fst a j₁ u h1 ha'
            have hu2 := hmapEl_fst b j₂ u h2 hb'
            exact congrArg (fun d ↦ some (ULift.up d)) (hu1.symm.trans hu2)
      cases h1 : α.toFun (some a) with
      | none =>
        have ha' : mapEl a = some u := ha
        rw [hmapEl_none _ h1] at ha'; cases ha'
      | some j =>
        have h2 : α.toFun (some b) = some j := hαeq.symm.trans h1
        rcases htf.1.2.2.2.2 a b j h1 h2 with h | h
        · exact Or.inl ⟨h, ha.trans hb.symm⟩
        · exact Or.inr ⟨h, hb.trans ha.symm⟩
  · intro u
    rcases hu : finSigmaFinEquiv.symm u.down with ⟨j, s⟩
    have hu' : u = ⟨finSigmaFinEquiv ⟨j, s⟩⟩ := by
      apply ULift.ext
      exact (Equiv.apply_symm_apply (@finSigmaFinEquiv _ (blockLen Y hY q₀)) u.down).symm.trans
        (congrArg _ hu)
    have hα₀_imp : ∀ i, α₀.toFun (some i) = some u → α.toFun (some i) = some ⟨j⟩ := by
      intro i hi
      change mapEl i = some u at hi
      cases h1 : α.toFun (some i) with
      | none => rw [hmapEl_none _ h1] at hi; cases hi
      | some j₁ =>
        have hu1 : (finSigmaFinEquiv.symm u.down).1 = j₁.down := by
          dsimp only [mapEl, initMapEl] at hi; rw [h1] at hi; dsimp only at hi
          by_cases hm : yC₁ Y hY j₁ ≠ yC₂ Y hY j₁
          · rw [dite_eq_left hm] at hi; split_ifs at hi
            all_goals exact phiObjTens_fst_of_some_eq Y hY q₀ hi
          · rw [dite_eq_right hm] at hi
            exact phiObjTens_fst_of_some_eq Y hY q₀ hi
        exact congrArg (fun d ↦ some (ULift.up d)) (hu1.symm.trans (congrArg Sigma.fst hu))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hemp
      by_cases hm : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩
      · exfalso
        let jm : MCoords Y hY := ⟨⟨j⟩, hm⟩
        by_cases hs0 : s.val = 0
        · obtain ⟨i, hiα, hic1, _⟩ := (hm_has_01_12 jm).1
          apply hemp i
          change mapEl i = some u
          dsimp only [mapEl, initMapEl]; rw [hiα]; dsimp only [jm]; rw [dite_eq_left hm]
          change (if xC₁ i = 0 then _ else _) = _
          simp only [hic1, ↓reduceIte]; rw [hu']
          apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v)))
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hs0.symm))
        · by_cases hsL : s.val = (midSet jm).card + 1
          · obtain ⟨i, hiα, hic1, hic2⟩ := (hm_has_01_12 jm).2
            apply hemp i
            change mapEl i = some u
            dsimp only [mapEl, initMapEl]; rw [hiα]; dsimp only [jm]; rw [dite_eq_left hm]
            have hne0 : xC₁ i ≠ 0 := by rw [hic1]; decide
            have hnotm : i.down ∉ midSet jm := by
              intro hmem; dsimp only [midSet, initMidSet] at hmem
              have := (Finset.mem_filter.1 hmem).2.2.2; change xC₂ i = 1 at this
              rw [hic2] at this; cases this
            change (if xC₁ i = 0 then _ else if _ : i.down ∈ midSet jm then _ else _) = _
            simp only [hne0, hnotm, ↓reduceIte, ↓reduceDIte]; rw [hu']
            apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v)))
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hsL.symm))
          · have hslt : s.val - 1 < (midSet jm).card := by
              have hlt : s.val < blockLen Y hY q₀ j := s.isLt
              have hbl : blockLen Y hY q₀ j = (midSet jm).card + 2 := by
                dsimp only [blockLen, q₀, initQ₀]; rw [dite_eq_left hm]; rfl
              omega
            obtain ⟨a, ⟨ha, har⟩, -⟩ := hmidRank_bij jm ⟨s.val - 1, hslt⟩
            apply hemp ⟨a⟩
            change mapEl ⟨a⟩ = some u
            have ha' : a ∈ initMidSet Y hY X hX f jm := ha
            dsimp only [initMidSet] at ha'
            have haα : α.toFun (some ⟨a⟩) = some jm.1 := (Finset.mem_filter.1 ha').2.1
            have hac1 : xC₁ ⟨a⟩ = 1 := (Finset.mem_filter.1 ha').2.2.1
            have hne0 : xC₁ ⟨a⟩ ≠ 0 := by rw [hac1]; decide
            dsimp only [mapEl, initMapEl]; rw [haα]; dsimp only [jm]; rw [dite_eq_left hm]
            change (if xC₁ ⟨a⟩ = 0 then _ else if _ : a ∈ midSet jm then _ else _) = _
            simp only [hne0, ha, ↓reduceIte, ↓reduceDIte]; rw [hu']
            apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v)))
            refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
            change midRank jm ⟨a⟩ + 1 = s.val; rw [har]; dsimp; omega
      · have hEq : yC₁ Y hY ⟨j⟩ = yC₂ Y hY ⟨j⟩ := Classical.not_not.1 hm
        apply Fin.ext; rw [hlam₀, hlam₀]
        change (blockC₁ Y hY q₀ (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2).val =
          (blockC₂ Y hY q₀ (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2).val
        rw [hu]; simp [blockC₁, blockC₂, hEq]
    · intro i₀ hi₀ hmin
      have hi0α := hα₀_imp i₀ hi₀
      apply Fin.ext; rw [hlam₀]
      change (blockC₁ Y hY q₀ (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2).val =
        (xC₁ i₀).val
      rw [hu]
      by_cases hm : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩
      · let jm : MCoords Y hY := ⟨⟨j⟩, hm⟩
        dsimp only [blockC₁]; rw [dite_eq_left hm]
        change mapEl i₀ = some u at hi₀
        dsimp only [mapEl, initMapEl] at hi₀; rw [hi0α] at hi₀; dsimp only at hi₀; rw [dite_eq_left hm] at hi₀
        change (if xC₁ i₀ = 0 then _ else if _ : i₀.down ∈ midSet jm then _ else _) = _ at hi₀
        split_ifs at hi₀ with h0 hmid
        · have hs0 : s.val = 0 := by
            have := congrArg ULift.down (Option.some.inj hi₀); rw [hu'] at this
            have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
            simpa using (congrArg Fin.val this).symm
          simp [hs0, h0]
        · have hspos : s.val ≠ 0 := by
            have := congrArg ULift.down (Option.some.inj hi₀); rw [hu'] at this
            have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
            have hv := (congrArg Fin.val this).symm; dsimp at hv; omega
          dsimp only [midSet, initMidSet] at hmid
          have hc1 : xC₁ i₀ = 1 := (Finset.mem_filter.1 hmid).2.2.1
          simp [hspos, hc1]
        · have hspos : s.val ≠ 0 := by
            have := congrArg ULift.down (Option.some.inj hi₀); rw [hu'] at this
            have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
            have hv := (congrArg Fin.val this).symm; dsimp at hv; omega
          obtain ⟨i12, hi12α, hi12c1, hi12c2⟩ := (hm_has_01_12 jm).2
          have hi12u : α₀.toFun (some i12) = some u := by
            change mapEl i12 = some u
            dsimp only [mapEl, initMapEl]; rw [hi12α]; dsimp only [jm]; rw [dite_eq_left hm]
            have hne0 : xC₁ i12 ≠ 0 := by rw [hi12c1]; decide
            have hnotm : i12.down ∉ midSet jm := by
              intro hmem; dsimp only [midSet, initMidSet] at hmem
              have := (Finset.mem_filter.1 hmem).2.2.2; change xC₂ i12 = 1 at this
              rw [hi12c2] at this; cases this
            change (if xC₁ i12 = 0 then _ else if _ : i12.down ∈ midSet jm then _ else _) = _
            simp only [hne0, hnotm, ↓reduceIte, ↓reduceDIte]
            exact hi₀
          have hle12 := (hmin i12 hi12u).1
          have hc1_le : (xC₁ i₀).val ≤ 1 := by
            by_cases heq : i₀ = i12
            · rw [heq, hi12c1]; rfl
            · have := hfiber_mono ⟨j⟩ i₀ i12 hi0α hi12α hle12 heq
              have := Fin.le_def.1 (hxValid i₀).1; rw [hi12c1] at *; omega
          have hc1_ne0 : (xC₁ i₀).val ≠ 0 := fun hz ↦ h0 (Fin.ext hz)
          simp only [hspos, ↓reduceIte]; change 1 = (xC₁ i₀).val; omega
      · simp only [blockC₁, hm, ↓reduceDIte]
        exact congrArg Fin.val (hnonm_const ⟨j⟩ hm i₀ hi0α).1.symm
    · intro i₁ hi₁ hmax
      have hi1α := hα₀_imp i₁ hi₁
      apply Fin.ext; rw [hlam₀]
      change (blockC₂ Y hY q₀ (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2).val =
        (xC₂ i₁).val
      rw [hu]
      by_cases hm : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩
      · let jm : MCoords Y hY := ⟨⟨j⟩, hm⟩
        dsimp only [blockC₂]; rw [dite_eq_left hm]
        change mapEl i₁ = some u at hi₁
        dsimp only [mapEl, initMapEl] at hi₁; rw [hi1α] at hi₁; dsimp only at hi₁; rw [dite_eq_left hm] at hi₁
        change (if xC₁ i₁ = 0 then _ else if _ : i₁.down ∈ midSet jm then _ else _) = _ at hi₁
        split_ifs at hi₁ with h0 hmid
        · have hs0 : s.val = 0 := by
            have := congrArg ULift.down (Option.some.inj hi₁); rw [hu'] at this
            have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
            simpa using (congrArg Fin.val this).symm
          have hneL : s.val ≠ (AsSmall.down.obj (q₀ jm)).unop.len + 1 := by simp [hs0]
          obtain ⟨i01, hi01α, hi01c1, hi01c2⟩ := (hm_has_01_12 jm).1
          have hi01u : α₀.toFun (some i01) = some u := by
            change mapEl i01 = some u
            dsimp only [mapEl, initMapEl]; rw [hi01α]; dsimp only [jm]; rw [dite_eq_left hm]
            change (if xC₁ i01 = 0 then _ else _) = _; simp only [hi01c1, ↓reduceIte]
            exact hi₁
          have hle01 := (hmax i01 hi01u).1
          have hc2_ge : 1 ≤ (xC₂ i₁).val := by
            by_cases heq : i01 = i₁
            · rw [← heq, hi01c2]; rfl
            · have := hfiber_mono ⟨j⟩ i01 i₁ hi01α hi1α hle01 heq
              have := Fin.le_def.1 (hxValid i₁).1; rw [hi01c2] at *; omega
          have hc2_le : (xC₂ i₁).val ≤ 1 := by
            have := (hxValid i₁).2; rw [h0] at this; exact this
          dsimp only [jm] at hneL
          simp only [hneL, ↓reduceIte]; change 1 = (xC₂ i₁).val; omega
        · have hneL : s.val ≠ (AsSmall.down.obj (q₀ ⟨⟨j⟩, hm⟩)).unop.len + 1 := by
            have := congrArg ULift.down (Option.some.inj hi₁); rw [hu'] at this
            have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
            have hv : s.val = midRank jm i₁ + 1 := (congrArg Fin.val this).symm
            have hlt := hmidRank_lt jm i₁ hmid
            change s.val ≠ (midSet jm).card + 1; omega
          dsimp only [midSet, initMidSet] at hmid
          have hc2 : xC₂ i₁ = 1 := (Finset.mem_filter.1 hmid).2.2.2
          simp only [hneL, ↓reduceIte]; rw [hc2]
        · have hsL : s.val = (AsSmall.down.obj (q₀ ⟨⟨j⟩, hm⟩)).unop.len + 1 := by
            have := congrArg ULift.down (Option.some.inj hi₁); rw [hu'] at this
            have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
            exact (congrArg Fin.val this).symm
          have hc2 : xC₂ i₁ = 2 := by
            have hv := hxValid i₁
            have hnotm : ¬ (xC₁ i₁ = 1 ∧ xC₂ i₁ = 1) := fun ⟨hc1, hc2⟩ ↦
              hmid (by dsimp only [midSet, initMidSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1α, hc1, hc2⟩)
            have haLt := (xC₁ i₁).isLt
            have hbLt := (xC₂ i₁).isLt
            have hab := Fin.le_def.1 hv.1
            have hab2 := hv.2
            have ha0 : (xC₁ i₁).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
            have hnot11 : ¬ ((xC₁ i₁).val = 1 ∧ (xC₂ i₁).val = 1) :=
              fun ⟨h1, h2⟩ ↦ hnotm ⟨Fin.ext h1, Fin.ext h2⟩
            exact Fin.ext (by omega)
          simp only [hsL, ↓reduceIte]; rw [hc2]
      · simp only [blockC₂, hm, ↓reduceDIte]
        exact congrArg Fin.val (hnonm_const ⟨j⟩ hm i₁ hi1α).2.symm
    · intro i i' hi hi' hle hne' hcons
      have hiα := hα₀_imp i hi
      have hi'α := hα₀_imp i' hi'
      refine (htf.2 ⟨j⟩).2.2.2 i i' hiα hi'α hle.1 hne' fun a ha hia hai' ↦ ?_
      have hma : α₀.toFun (some a) = some u := by
        change mapEl a = some u
        by_cases hm : yC₁ Y hY ⟨j⟩ ≠ yC₂ Y hY ⟨j⟩
        · let jm : MCoords Y hY := ⟨⟨j⟩, hm⟩
          change mapEl i = some u at hi
          change mapEl i' = some u at hi'
          have hmono1 : (xC₁ i).val ≤ (xC₁ a).val ∧ (xC₁ a).val ≤ (xC₁ i').val := by
            constructor
            · by_cases heq : i = a; · rw [heq]
              have := hfiber_mono ⟨j⟩ i a hiα ha hia heq
              have := Fin.le_def.1 (hxValid i).1; omega
            · by_cases heq : a = i'; · rw [heq]
              have := hfiber_mono ⟨j⟩ a i' ha hi'α hai' heq
              have := Fin.le_def.1 (hxValid a).1; omega
          have hmono2 : (xC₂ i).val ≤ (xC₂ a).val ∧ (xC₂ a).val ≤ (xC₂ i').val := by
            constructor
            · by_cases heq : i = a; · rw [heq]
              have := hfiber_mono ⟨j⟩ i a hiα ha hia heq
              have := Fin.le_def.1 (hxValid a).1; omega
            · by_cases heq : a = i'; · rw [heq]
              have := hfiber_mono ⟨j⟩ a i' ha hi'α hai' heq
              have := Fin.le_def.1 (hxValid i').1; omega
          dsimp only [mapEl, initMapEl] at hi hi' ⊢
          rw [hiα] at hi; rw [hi'α] at hi'; rw [ha]
          dsimp only at hi hi' ⊢
          rw [dite_eq_left hm] at hi hi' ⊢
          change (if xC₁ i = 0 then _ else if _ : i.down ∈ midSet jm then _ else _) = _ at hi
          change (if xC₁ i' = 0 then _ else if _ : i'.down ∈ midSet jm then _ else _) = _ at hi'
          change (if xC₁ a = 0 then _ else if _ : a.down ∈ midSet jm then _ else _) = _
          split_ifs at hi with h0i hmidi
          · have h0i' : xC₁ i' = 0 := by
              split_ifs at hi' with h0' hmid'
              · exact h0'
              · exfalso
                have := congrArg ULift.down (Option.some.inj (hi.trans hi'.symm))
                have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
                have hv := congrArg Fin.val this; simp at hv
              · exfalso
                have := congrArg ULift.down (Option.some.inj (hi.trans hi'.symm))
                have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
                have hv := congrArg Fin.val this; simp at hv
            have h0a : xC₁ a = 0 := Fin.ext (by rw [h0i'] at hmono1; omega)
            simp only [h0a, ↓reduceIte]; exact hi
          · exfalso
            split_ifs at hi' with h0' hmid'
            · have := congrArg ULift.down (Option.some.inj (hi.trans hi'.symm))
              have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
              have hv := congrArg Fin.val this; simp at hv
            · have := congrArg ULift.down (Option.some.inj (hi.trans hi'.symm))
              have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
              have hv : midRank jm i + 1 = midRank jm i' + 1 := congrArg Fin.val this
              have := (hmidRank_mono jm i i' hmidi hmid' hle.1).2 hne'
              omega
            · have := congrArg ULift.down (Option.some.inj (hi.trans hi'.symm))
              have := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2
              have hv := congrArg Fin.val this
              have := hmidRank_lt jm i hmidi
              change midRank jm i + 1 = (midSet jm).card + 1 at hv; omega
          · have hc2i : xC₂ i = 2 :=
              xC₂_eq_two_of_ne_zero_not_mid (hxValid i).1 (hxValid i).2 h0i fun ⟨hc1, hc2⟩ ↦
                hmidi (by dsimp only [midSet, initMidSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hiα, hc1, hc2⟩)
            have hc2a : xC₂ a = 2 := Fin.ext (by rw [hc2i] at hmono2; have := (xC₂ a).isLt; omega)
            have hne0a : xC₁ a ≠ 0 := by
              intro hz; have := (hxValid a).2; rw [hz, hc2a] at this; simp at this
            have hnotma : a.down ∉ midSet jm := by
              intro hmem; dsimp only [midSet, initMidSet] at hmem
              have := (Finset.mem_filter.1 hmem).2.2.2; change xC₂ a = 1 at this
              rw [hc2a] at this; cases this
            simp only [hne0a, hnotma, ↓reduceIte, ↓reduceDIte]; exact hi
        · change mapEl i = some u at hi
          dsimp only [mapEl, initMapEl] at hi ⊢; rw [hiα] at hi; rw [ha]; dsimp only at hi ⊢
          rw [dite_eq_right hm] at hi ⊢; exact hi
      have hma' : mapEl a = some u := hma
      have hi_m : mapEl i = some u := hi
      have hi'_m : mapEl i' = some u := hi'
      exact hcons a hma ⟨hia, hi_m.trans hma'.symm⟩ ⟨hai', hma'.trans hi'_m.symm⟩

private def initG
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    X ⟶ (phiObj Y hY (initQ₀ Y hY X hX f)).obj :=
  let q₀ := initQ₀ Y hY X hX f
  let gTens : TensHom (eObj X.obj) (phiObjTens Y hY q₀) :=
    ⟨((initα₀ Y hY X hX f,
       initLe₀ Y hY X hX f),
      initLam₀ Y hY X hX f),
     init_hgProp Y hY X hX f⟩
  let h0 : eObj (phiObj Y hY q₀).obj.obj = phiObjTens Y hY q₀ := eObj.apply_symm_apply _
  ⟨((eHom _ _).symm (tensHomCastBoth rfl h0 gTens), homOfLE (by rw [hX]; exact le_rfl)), by
    have hXk := init_hXk X hX
    have hdegX : AsSmall.up.obj (op ⦋(eObj X.obj).2.1⦌) = delta1ToDeltaOp.obj X.fiber := X.deg
    have hdegQ : AsSmall.up.obj (op ⦋(eObj (phiObj Y hY q₀).obj.obj).2.1⦌) =
        delta1ToDeltaOp.obj (⟨0⟩ : ULift.{u} (Fin 2)) := (phiObj Y hY q₀).obj.deg
    change AsSmall.up.map ((eHom _ _ ((eHom _ _).symm _)).1.2).op ≫ eqToHom hdegQ =
      eqToHom hdegX ≫ delta1ToDeltaOp.map _
    rw [Equiv.apply_symm_apply]
    have hc := tensHomCastBoth_lam rfl h0 gTens
    simp only [eqToHom_refl, Category.id_comp] at hc
    have hlam_eq : AsSmall.up.map gTens.1.2.op =
        eqToHom (congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) hXk) := by
      dsimp only [gTens, initLam₀]
      rw [eqToHom_op, eqToHom_map]
    have h1 : AsSmall.up.map (tensHomCastBoth rfl h0 gTens).1.2.op =
        AsSmall.up.map gTens.1.2.op ≫
          eqToHom (congrArg (fun z : TensObj.{u} ↦ AsSmall.up.obj (op ⦋z.2.1⦌)) h0.symm) := by
      rw [← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [h1, Category.assoc, eqToHom_trans, hlam_eq, eqToHom_trans]
    have hhom : (homOfLE (by rw [hX]) : X.fiber ⟶ ⟨0⟩) =
        eqToHom hX := Subsingleton.elim _ _
    erw [hhom, eqToHom_map delta1ToDeltaOp hX, eqToHom_trans]⟩



private theorem eHom_initG
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    eHom X.obj (phiObj Y hY (initQ₀ Y hY X hX f)).obj.obj (initG Y hY X hX f).1.1 =
      tensHomCastBoth rfl (eObj.apply_symm_apply _)
        ⟨((initα₀ Y hY X hX f, initLe₀ Y hY X hX f), initLam₀ Y hY X hX f),
         init_hgProp Y hY X hX f⟩ := by
  dsimp only [initG]; exact Equiv.apply_symm_apply _ _

private theorem eHom_phiMap
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    {q₁ q₂ : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ} (θ : q₁ ⟶ q₂) :
    eHom (phiObj Y hY q₁).obj.obj (phiObj Y hY q₂).obj.obj (phiMap Y hY θ).hom.1.1 =
      tensHomCastBoth (eObj.apply_symm_apply _) (eObj.apply_symm_apply _) (phiMapTens Y hY θ) := by
  dsimp only [phiMap]; exact Equiv.apply_symm_apply _ _

private theorem eHom_phiHom
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (q : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :
    eHom (phiObj Y hY q).obj.obj Y.obj (phiHom Y hY q).1.1 =
      tensHomCastLeft (eObj.apply_symm_apply _) (phiHomTens Y hY q) := by
  dsimp only [phiHom]; exact Equiv.apply_symm_apply _ _

private theorem tensHomCastBoth_comp_left_eq {x y y' z : TensObj.{u}} (hy : y = y')
    (f : TensHom x y') (g : TensHom y' z) :
    ((tensHomCastBoth rfl hy f).1.1.1 ≫ (tensHomCastLeft hy g).1.1.1,
      fun a b ↦ ∃ p q, (tensHomCastBoth rfl hy f).1.1.1.toFun (some a) = some p ∧
        (tensHomCastBoth rfl hy f).1.1.1.toFun (some b) = some q ∧
        (tensHomCastLeft hy g).1.1.2 p q ∧ (p = q → (tensHomCastBoth rfl hy f).1.1.2 a b)) =
    (f.1.1.1 ≫ g.1.1.1,
      fun a b ↦ ∃ p q, f.1.1.1.toFun (some a) = some p ∧
        f.1.1.1.toFun (some b) = some q ∧
        g.1.1.2 p q ∧ (p = q → f.1.1.2 a b)) ∧
    (tensHomCastLeft hy g).1.2 ≫ (tensHomCastBoth rfl hy f).1.2 = g.1.2 ≫ f.1.2 := by
  subst hy; exact ⟨rfl, rfl⟩

private theorem init_hgf
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y) :
    initG Y hY X hX f ≫
      phiHom Y hY (initQ₀ Y hY X hX f) = f := by
  classical
  have hXk := init_hXk X hX
  have hYk := init_hYk Y hY
  let tf := eHom X.obj Y.obj f.1.1
  let α := tf.1.1.1
  let le := tf.1.1.2
  have htf := tf.2
  let xC₁ := initXC₁ X hX
  let xC₂ := initXC₂ X hX
  have hxValid : ∀ i, xC₁ i ≤ xC₂ i ∧ (xC₂ i).val ≤ (xC₁ i).val + 1 := init_hxValid X hX
  have hlam := init_hlam Y hY X hX f
  have hfiber_mono : ∀ j a b, α.toFun (some a) = some j → α.toFun (some b) = some j →
      le a b → a ≠ b → (xC₂ a).val ≤ (xC₁ b).val := init_hfiber_mono Y X hX f
  let midSet := initMidSet Y hY X hX f
  let q₀ := initQ₀ Y hY X hX f
  let midRank := initMidRank Y hY X hX f
  have hmidRank_lt : ∀ j i, i.down ∈ midSet j → midRank j i < (midSet j).card :=
    init_hmidRank_lt Y hY X hX f
  have hmidRank_mono : ∀ jm a b, a.down ∈ midSet jm → b.down ∈ midSet jm →
      (eHom X.obj Y.obj f.1.1).1.1.2 a b →
      midRank jm a ≤ midRank jm b ∧ (a ≠ b → midRank jm a < midRank jm b) :=
    init_hmidRank_mono Y hY X hX f
  let mapEl := initMapEl Y hY X hX f
  let α₀ := initα₀ Y hY X hX f
  let le₀ := initLe₀ Y hY X hX f
  let lam₀ := initLam₀ Y hY X hX f
  let h0 : eObj (phiObj Y hY q₀).obj.obj = phiObjTens Y hY q₀ := eObj.apply_symm_apply _
  let g := initG Y hY X hX f
  apply Subtype.ext; refine Prod.ext ?_ (Subsingleton.elim _ _)
  apply (eHom _ _).injective; apply Subtype.ext; erw [hcomp]
  dsimp only [g, initG, phiHom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let gTens : TensHom (eObj X.obj) (phiObjTens Y hY q₀) :=
    ⟨((α₀, le₀), lam₀), init_hgProp Y hY X hX f⟩
  have hcast := tensHomCastBoth_comp_left_eq h0 gTens (phiHomTens Y hY q₀)
  change ((((tensHomCastBoth rfl h0 gTens).1.1.1 ≫ (tensHomCastLeft h0 (phiHomTens Y hY q₀)).1.1.1, _), _)) = tf.1
  rw [hcast.1, hcast.2]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply Pointed.Hom.ext; funext a; cases a with
    | none => exact tf.1.1.1.map_point.symm
    | some i =>
      change (phiHomTens Y hY q₀).1.1.1.toFun (mapEl i) = α.toFun (some i)
      dsimp only [mapEl, initMapEl]
      cases hαi : α.toFun (some i) with
      | none => rfl
      | some j =>
        dsimp only
        by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
        · rw [dite_eq_left hm]; split_ifs
          all_goals
            dsimp only [phiHomTens]
            rw [Option.map_some, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₀))]
        · rw [dite_eq_right hm]
          dsimp only [phiHomTens]
          rw [Option.map_some, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₀))]
  · funext a b; apply propext; constructor
    · rintro ⟨p, p', hp, hp', hle', himp⟩
      have hmapEl_fst : ∀ i j₁ v, α.toFun (some i) = some j₁ → mapEl i = some v →
          (finSigmaFinEquiv.symm v.down).1 = j₁.down := by
        intro i j₁ v h1 h2
        dsimp only [mapEl, initMapEl] at h2; rw [h1] at h2; dsimp only at h2
        by_cases hm : yC₁ Y hY j₁ ≠ yC₂ Y hY j₁
        · rw [dite_eq_left hm] at h2; split_ifs at h2
          all_goals exact phiObjTens_fst_of_some_eq Y hY q₀ h2
        · rw [dite_eq_right hm] at h2
          exact phiObjTens_fst_of_some_eq Y hY q₀ h2
      have hαa : ∃ j, α.toFun (some a) = some j := by
        change mapEl a = some p at hp
        cases h1 : α.toFun (some a) with
        | none => dsimp only [mapEl] at hp; rw [initMapEl_of_none Y hY X hX f h1] at hp; cases hp
        | some j => exact ⟨j, rfl⟩
      obtain ⟨j, hj⟩ := hαa
      have hαb : α.toFun (some b) = some j := by
        have hp1 : (finSigmaFinEquiv.symm p.down).1 = j.down := hmapEl_fst a j p hj hp
        have hp2 : (finSigmaFinEquiv.symm p'.down).1 = j.down := hle'.1.symm.trans hp1
        change mapEl b = some p' at hp'
        cases h2 : α.toFun (some b) with
        | none => dsimp only [mapEl] at hp'; rw [initMapEl_of_none Y hY X hX f h2] at hp'; cases hp'
        | some j' =>
          have hj' : (finSigmaFinEquiv.symm p'.down).1 = j'.down := hmapEl_fst b j' p' h2 hp'
          exact congrArg (fun d ↦ some (ULift.up d)) (hj'.symm.trans hp2)
      by_cases heq : p = p'
      · exact (himp heq).1
      · rcases htf.1.2.2.2.2 a b j hj hαb with hab | hba
        · exact hab
        · exfalso
          have hba_le : (finSigmaFinEquiv.symm p'.down).2.val ≤
              (finSigmaFinEquiv.symm p.down).2.val := by
            change mapEl a = some p at hp; change mapEl b = some p' at hp'
            dsimp only [mapEl, initMapEl] at hp hp'; rw [hj] at hp; rw [hαb] at hp'
            dsimp only at hp hp'
            by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
            · rw [dite_eq_left hm] at hp hp'
              have hneba : b ≠ a := fun h ↦ heq (Option.some.inj (hp.symm.trans (h ▸ hp')))
              have hmono := hfiber_mono j b a hαb hj hba hneba
              change (if xC₁ a = 0 then _ else if _ : a.down ∈ midSet ⟨j, hm⟩ then _ else _) = _ at hp
              change (if xC₁ b = 0 then _ else if _ : b.down ∈ midSet ⟨j, hm⟩ then _ else _) = _ at hp'
              have hle_of_fin : ∀ {k₁ k₂ : Fin (eObj Y.obj).1.arity}
                  {t₁ : Fin (blockLen Y hY q₀ k₁)} {t₂ : Fin (blockLen Y hY q₀ k₂)},
                  t₁.val ≤ t₂.val →
                  (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k₁, t₁⟩)).2.val ≤
                    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k₂, t₂⟩)).2.val := by
                intro k₁ k₂ t₁ t₂ h; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h
              split_ifs at hp with h0a hma <;> split_ifs at hp' with h0b hmb
              all_goals
                have hp_eq := Option.some.inj hp
                have hp'_eq := Option.some.inj hp'
                subst hp_eq hp'_eq
                apply hle_of_fin; dsimp only
              · exact le_rfl
              · exfalso; dsimp only [midSet, initMidSet] at hmb; have := (Finset.mem_filter.1 hmb).2.2.2; change xC₂ b = 1 at this; rw [h0a] at hmono; omega
              · exfalso
                have hc2b : xC₂ b = 2 :=
                  xC₂_eq_two_of_ne_zero_not_mid (hxValid b).1 (hxValid b).2 h0b fun ⟨hc1, hc2⟩ ↦
                    hmb (by dsimp only [midSet, initMidSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hαb, hc1, hc2⟩)
                rw [hc2b, h0a] at hmono; simp at hmono
              · exact Nat.zero_le _
              · have := (hmidRank_mono ⟨j, hm⟩ b a hmb hma hba).1; omega
              · exfalso
                dsimp only [midSet, initMidSet] at hma; have hc1a : xC₁ a = 1 := (Finset.mem_filter.1 hma).2.2.1
                have hc2b : xC₂ b = 2 :=
                  xC₂_eq_two_of_ne_zero_not_mid (hxValid b).1 (hxValid b).2 h0b fun ⟨hc1, hc2⟩ ↦
                    hmb (by dsimp only [midSet, initMidSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hαb, hc1, hc2⟩)
                rw [hc2b, hc1a] at hmono; simp at hmono
              · exact Nat.zero_le _
              · have := hmidRank_lt ⟨j, hm⟩ b hmb; omega
              · exact le_rfl
            · rw [dite_eq_right hm] at hp hp'
              have hp_eq := Option.some.inj hp; have hp'_eq := Option.some.inj hp'
              subst hp_eq hp'_eq; exact le_rfl
          apply heq; apply ULift.ext; apply finSigmaFinEquiv.symm.injective
          have h2 := le_antisymm hle'.2 hba_le
          cases hsp : finSigmaFinEquiv.symm p.down
          cases hsp' : finSigmaFinEquiv.symm p'.down
          have h1 := hle'.1; rw [hsp, hsp'] at h1 h2; subst h1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
    · intro hab
      obtain ⟨j, ha, hb⟩ := htf.1.1 a b hab
      have hma : ∃ p, mapEl a = some p := by
        dsimp only [mapEl, initMapEl]; rw [ha]; dsimp only
        by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
        · rw [dite_eq_left hm]; split_ifs <;> exact ⟨_, rfl⟩
        · rw [dite_eq_right hm]; exact ⟨_, rfl⟩
      have hmb : ∃ p', mapEl b = some p' := by
        dsimp only [mapEl, initMapEl]; rw [hb]; dsimp only
        by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
        · rw [dite_eq_left hm]; split_ifs <;> exact ⟨_, rfl⟩
        · rw [dite_eq_right hm]; exact ⟨_, rfl⟩
      obtain ⟨p, hp⟩ := hma; obtain ⟨p', hp'⟩ := hmb
      refine ⟨p, p', hp, hp', ⟨?_, ?_⟩, fun heq ↦ ⟨hab, hp.trans (heq ▸ hp'.symm)⟩⟩
      · have hp1 : (finSigmaFinEquiv.symm p.down).1 = j.down := by
          dsimp only [mapEl, initMapEl] at hp; rw [ha] at hp; dsimp only at hp
          by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
          · rw [dite_eq_left hm] at hp; split_ifs at hp
            all_goals exact phiObjTens_fst_of_some_eq Y hY q₀ hp
          · rw [dite_eq_right hm] at hp; exact phiObjTens_fst_of_some_eq Y hY q₀ hp
        have hp2 : (finSigmaFinEquiv.symm p'.down).1 = j.down := by
          dsimp only [mapEl, initMapEl] at hp'; rw [hb] at hp'; dsimp only at hp'
          by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
          · rw [dite_eq_left hm] at hp'; split_ifs at hp'
            all_goals exact phiObjTens_fst_of_some_eq Y hY q₀ hp'
          · rw [dite_eq_right hm] at hp'; exact phiObjTens_fst_of_some_eq Y hY q₀ hp'
        exact hp1.trans hp2.symm
      · by_cases heqab : a = b
        · subst heqab; rw [Option.some.inj (hp.symm.trans hp')]
        · have hmono := hfiber_mono j a b ha hb hab heqab
          dsimp only [mapEl, initMapEl] at hp hp'; rw [ha] at hp; rw [hb] at hp'
          dsimp only at hp hp'
          by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
          · rw [dite_eq_left hm] at hp hp'
            change (if xC₁ a = 0 then _ else if _ : a.down ∈ midSet ⟨j, hm⟩ then _ else _) = _ at hp
            change (if xC₁ b = 0 then _ else if _ : b.down ∈ midSet ⟨j, hm⟩ then _ else _) = _ at hp'
            have hle_of_fin : ∀ {k₁ k₂ : Fin (eObj Y.obj).1.arity}
                {t₁ : Fin (blockLen Y hY q₀ k₁)} {t₂ : Fin (blockLen Y hY q₀ k₂)},
                t₁.val ≤ t₂.val →
                (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k₁, t₁⟩)).2.val ≤
                  (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨k₂, t₂⟩)).2.val := by
              intro k₁ k₂ t₁ t₂ h; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h
            split_ifs at hp with h0a hma <;> split_ifs at hp' with h0b hmb
            all_goals
              have hp_eq := Option.some.inj hp; have hp'_eq := Option.some.inj hp'
              subst hp_eq hp'_eq
              apply hle_of_fin; dsimp only
            · exact le_rfl
            · exact Nat.zero_le _
            · exact Nat.zero_le _
            · exfalso; dsimp only [midSet, initMidSet] at hma; have := (Finset.mem_filter.1 hma).2.2.2; change xC₂ a = 1 at this; rw [h0b] at hmono; omega
            · have := (hmidRank_mono ⟨j, hm⟩ a b hma hmb hab).1; omega
            · have := hmidRank_lt ⟨j, hm⟩ a hma; omega
            · exfalso
              have hc2a : xC₂ a = 2 :=
                xC₂_eq_two_of_ne_zero_not_mid (hxValid a).1 (hxValid a).2 h0a fun ⟨hc1, hc2⟩ ↦
                  hma (by dsimp only [midSet, initMidSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hc1, hc2⟩)
              rw [hc2a, h0b] at hmono; simp at hmono
            · exfalso
              dsimp only [midSet, initMidSet] at hmb; have hc1b : xC₁ b = 1 := (Finset.mem_filter.1 hmb).2.2.1
              have hc2a : xC₂ a = 2 :=
                xC₂_eq_two_of_ne_zero_not_mid (hxValid a).1 (hxValid a).2 h0a fun ⟨hc1, hc2⟩ ↦
                  hma (by dsimp only [midSet, initMidSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hc1, hc2⟩)
              rw [hc2a, hc1b] at hmono; simp at hmono
            · exact le_rfl
          · rw [dite_eq_right hm] at hp hp'
            have hp_eq := Option.some.inj hp; have hp'_eq := Option.some.inj hp'
            subst hp_eq hp'_eq; exact le_rfl
  · dsimp only [gTens, phiHomTens, lam₀, initLam₀]
    ext z
    have hz := congrArg Fin.val (hlam z)
    change ((eqToHom (congrArg SimplexCategory.mk hXk.symm)).toOrderHom
      (d1Map.toOrderHom ((eqToHom (congrArg SimplexCategory.mk hYk)).toOrderHom z))).val =
      (tf.1.2.toOrderHom z).val
    rw [eqToHom_simplex_val hXk.symm, hz]
    change (d1Map.toOrderHom ((eqToHom (congrArg SimplexCategory.mk hYk)).toOrderHom z)).val =
      (d1Map.toOrderHom (Fin.cast (by dsimp; omega) z)).val
    congr 2; ext; exact eqToHom_simplex_val hYk z


private theorem tensHomCastBoth_fst_comp {x y y' z : TensObj.{u}} (hy : y = y')
    (f : TensHom x y') (g : TensHom y z) :
    (tensHomCastBoth rfl hy f).1.1.1 ≫ g.1.1.1 = f.1.1.1 ≫ (tensHomCastLeft hy.symm g).1.1.1 := by
  subst hy; rfl

private theorem tensHomCastBoth_snd_comp {x y y' z : TensObj.{u}} (hy : y = y')
    (f : TensHom x y') (g : TensHom y z) (a b : ULift.{u} (Fin x.1.arity)) :
    (∃ p p', (tensHomCastBoth rfl hy f).1.1.1.toFun (some a) = some p ∧
      (tensHomCastBoth rfl hy f).1.1.1.toFun (some b) = some p' ∧
      g.1.1.2 p p' ∧ (p = p' → (tensHomCastBoth rfl hy f).1.1.2 a b)) ↔
    (∃ p p', f.1.1.1.toFun (some a) = some p ∧ f.1.1.1.toFun (some b) = some p' ∧
      (tensHomCastLeft hy.symm g).1.1.2 p p' ∧ (p = p' → f.1.1.2 a b)) := by
  subst hy; rfl

private theorem tensHomCastBoth_lam_comp {x y y' z : TensObj.{u}} (hy : y = y')
    (f : TensHom x y') (g : TensHom y z) :
    g.1.2 ≫ (tensHomCastBoth rfl hy f).1.2 = (tensHomCastLeft hy.symm g).1.2 ≫ f.1.2 := by
  subst hy; rfl

private theorem tensHomCastBoth_lam_val {x y y' : TensObj.{u}} (hy : y = y')
    (f : TensHom x y') (hx2 : x.2.1 = 2) (hy2 : y.2.1 = 2)
    (hf : AsSmall.up.map f.1.2.op ≫ eqToHom (congrArg (fun t : TensObj.{u} ↦ AsSmall.up.obj (op ⦋t.2.1⦌)) hy.symm) =
      eqToHom (congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) (hx2.trans hy2.symm)))
    (z : Fin (y.2.1 + 1)) :
    ((tensHomCastBoth rfl hy f).1.2.toOrderHom z).val = z.val := by
  subst hy
  rcases x with ⟨x1, xk, xc⟩
  rcases y with ⟨y1, yk, yc⟩
  dsimp only at hx2 hy2 hf z ⊢
  subst hx2 hy2
  simp only [eqToHom_refl, Category.comp_id] at hf
  have h1 : f.1.2 = 𝟙 ⦋2⦌ := by
    have h2 := congrArg (fun m ↦ (AsSmall.down.map m).unop) hf
    exact h2
  change (f.1.2.toOrderHom z).val = z.val
  rw [h1]; rfl

private theorem init_unique
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩)
    (X : TensSuccCat Tens eObj eHom hid hcomp) (hX : X.fiber = ⟨0⟩) (f : X ⟶ Y)
    (q' : MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)
    (g' : X ⟶ (phiObj Y hY q').obj)
    (hg' : g' ≫ phiHom Y hY q' = f) :
    ∃! θ : initQ₀ Y hY X hX f ⟶ q',
      initG Y hY X hX f ≫ ((phiFunctor Y hY).map θ).left.hom = g' := by
  classical
  have hXk := init_hXk X hX
  let tf := eHom X.obj Y.obj f.1.1
  let α := tf.1.1.1
  let le := tf.1.1.2
  have htf := tf.2
  let xC₁ := initXC₁ X hX
  let xC₂ := initXC₂ X hX
  have hxValid : ∀ i, xC₁ i ≤ xC₂ i ∧ (xC₂ i).val ≤ (xC₁ i).val + 1 := init_hxValid X hX
  have hfiber_mono : ∀ j a b, α.toFun (some a) = some j → α.toFun (some b) = some j →
      le a b → a ≠ b → (xC₂ a).val ≤ (xC₁ b).val := init_hfiber_mono Y X hX f
  have exists_min_max := init_exists_min_max Y X f
  let midSet := initMidSet Y hY X hX f
  let q₀ := initQ₀ Y hY X hX f
  let midRank := initMidRank Y hY X hX f
  have hmidRank_lt : ∀ j i, i.down ∈ midSet j → midRank j i < (midSet j).card :=
    init_hmidRank_lt Y hY X hX f
  have hmidRank_mono : ∀ jm a b, a.down ∈ midSet jm → b.down ∈ midSet jm →
      (eHom X.obj Y.obj f.1.1).1.1.2 a b →
      midRank jm a ≤ midRank jm b ∧ (a ≠ b → midRank jm a < midRank jm b) :=
    init_hmidRank_mono Y hY X hX f
  have hmidRank_bij : ∀ (jm : MCoords Y hY) (r : Fin (midSet jm).card),
      ∃! a : Fin (eObj X.obj).1.arity, a ∈ midSet jm ∧ midRank jm ⟨a⟩ = r.val :=
    init_hmidRank_bij Y hY X hX f
  let mapEl := initMapEl Y hY X hX f
  let α₀ := initα₀ Y hY X hX f
  let le₀ := initLe₀ Y hY X hX f
  let lam₀ := initLam₀ Y hY X hX f
  have hlam₀ : ∀ z : Fin 3, (lam₀.toOrderHom z).val = z.val := fun z ↦
    eqToHom_simplex_val hXk.symm z
  let h0 : eObj (phiObj Y hY q₀).obj.obj = phiObjTens Y hY q₀ := eObj.apply_symm_apply _
  let g := initG Y hY X hX f
  have hgf : g ≫ phiHom Y hY q₀ = f := init_hgf Y hY X hX f
  let h1 : eObj (phiObj Y hY q').obj.obj = phiObjTens Y hY q' := eObj.apply_symm_apply _
  let tg' : TensHom (eObj X.obj) (phiObjTens Y hY q') :=
    tensHomCastBoth rfl h1.symm (eHom X.obj (phiObj Y hY q').obj.obj g'.1.1)
  have htg'_comp : tg'.1.1.1 ≫ (phiHomTens Y hY q').1.1.1 = α := by
    have hcomp' := congrArg (fun z : X ⟶ Y ↦ (eHom X.obj Y.obj z.1.1).1.1.1) hg'
    have hc := congrArg (fun t ↦ t.1.1) (hcomp g'.1.1 (phiHom Y hY q').1.1)
    erw [hc] at hcomp'
    dsimp only [phiHom] at hcomp'
    rw [Equiv.apply_symm_apply] at hcomp'
    exact (tensHomCastBoth_fst_comp h1.symm _ _).trans hcomp'
  have htg'_le : ∀ a b, le a b ↔
      ∃ p p', tg'.1.1.1.toFun (some a) = some p ∧ tg'.1.1.1.toFun (some b) = some p' ∧
        (phiHomTens Y hY q').1.1.2 p p' ∧ (p = p' → tg'.1.1.2 a b) := by
    have hcomp' := congrArg (fun z : X ⟶ Y ↦ (eHom X.obj Y.obj z.1.1).1.1.2) hg'
    have hc := congrArg (fun t ↦ t.1.2) (hcomp g'.1.1 (phiHom Y hY q').1.1)
    erw [hc] at hcomp'
    dsimp only [phiHom] at hcomp'
    rw [Equiv.apply_symm_apply] at hcomp'
    intro a b
    exact (iff_of_eq (congrFun (congrFun hcomp'.symm a) b)).trans
      (tensHomCastBoth_snd_comp h1.symm _ _ a b).symm
  have htg'_lam : ∀ z : Fin 3, (tg'.1.2.toOrderHom z).val = z.val := by
    have hlam' : AsSmall.up.map (eHom X.obj (phiObj Y hY q').obj.obj g'.1.1).1.2.op ≫
        eqToHom (phiObj Y hY q').obj.deg = eqToHom X.deg ≫ delta1ToDeltaOp.map g'.1.2 := g'.2
    have hX' : X.fiber = (phiObj Y hY q').obj.fiber := hX
    have hg12 : g'.1.2 = eqToHom hX' := Subsingleton.elim _ _
    have hmap : delta1ToDeltaOp.map (eqToHom hX') = eqToHom (congrArg delta1ToDeltaOp.obj hX') :=
      eqToHom_map delta1ToDeltaOp hX'
    rw [hg12, hmap, eqToHom_trans] at hlam'
    have hf : AsSmall.up.map (eHom X.obj (phiObj Y hY q').obj.obj g'.1.1).1.2.op ≫
        eqToHom (congrArg (fun t : TensObj.{u} ↦ AsSmall.up.obj (op ⦋t.2.1⦌)) h1) =
        eqToHom (congrArg (fun m ↦ AsSmall.up.obj (op ⦋m⦌)) hXk) := by
      have h' := congrArg (· ≫ eqToHom (rfl : delta1ToDeltaOp.obj (⟨0⟩ : ULift.{u} (Fin 2)) =
        AsSmall.up.obj (op ⦋2⦌))) hlam'
      erw [Category.assoc, eqToHom_trans, eqToHom_trans] at h'
      exact h'
    exact fun z ↦ tensHomCastBoth_lam_val h1.symm _ hXk rfl hf z
  -- Extract the coordinate value of `tg'` on any element of fiber `j`.
  have htg'_some : ∀ i j, α.toFun (some i) = some j →
      ∃ t : Fin (blockLen Y hY q' j.down),
        tg'.1.1.1.toFun (some i) = some ⟨finSigmaFinEquiv ⟨j.down, t⟩⟩ := by
    intro i j hi
    have hne : tg'.1.1.1.toFun (some i) ≠ none := by
      intro hnone
      have h := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj Y.obj).1 ↦ f.toFun (some i)) htg'_comp
      change (phiHomTens Y hY q').1.1.1.toFun (tg'.1.1.1.toFun (some i)) = α.toFun (some i) at h
      rw [hnone, (phiHomTens Y hY q').1.1.1.map_point, hi] at h
      cases h
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    rcases hs : finSigmaFinEquiv.symm p.down with ⟨j', t⟩
    have hj' : j' = j.down := by
      have h := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj Y.obj).1 ↦ f.toFun (some i)) htg'_comp
      change (phiHomTens Y hY q').1.1.1.toFun (tg'.1.1.1.toFun (some i)) = α.toFun (some i) at h
      rw [hp, hi] at h
      have := Option.some.inj h; simpa [phiHomTens, hs] using congrArg ULift.down this
    subst hj'
    refine ⟨t, hp.trans (congrArg (fun d ↦ some (ULift.up d)) ?_)⟩
    exact (Equiv.apply_symm_apply (@finSigmaFinEquiv _ (blockLen Y hY q')) p.down).symm.trans
      (congrArg finSigmaFinEquiv hs)
  have htg'_none : ∀ i, α.toFun (some i) = none → tg'.1.1.1.toFun (some i) = none := by
    intro i hi
    by_contra hne
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    have h := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj Y.obj).1 ↦ f.toFun (some i)) htg'_comp
    change (phiHomTens Y hY q').1.1.1.toFun (tg'.1.1.1.toFun (some i)) = α.toFun (some i) at h
    rw [hp, hi] at h; simp [phiHomTens] at h
  -- For `j ∈ MCoords`, `xC₁ i = 0` must go to `t = 0`, and `xC₂ i = 2` must go to `t = last`.
  have htg'_region0 : ∀ (jm : MCoords Y hY) (i : ULift.{u} (Fin (eObj X.obj).1.arity)),
      α.toFun (some i) = some jm.1 → xC₁ i = 0 →
      tg'.1.1.1.toFun (some i) =
        some ⟨finSigmaFinEquiv ⟨jm.1.down, ⟨0, by simp [blockLen, jm.2]⟩⟩⟩ := by
    intro jm i hi hc1
    obtain ⟨t, ht⟩ := htg'_some i jm.1 hi
    suffices ht0 : t.val = 0 by rw [ht]; apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v))); exact Sigma.ext rfl (heq_of_eq (Fin.ext ht0))
    by_contra hne0
    let u : ULift.{u} (Fin (phiObjTens Y hY q').1.arity) := ⟨finSigmaFinEquiv ⟨jm.1.down, t⟩⟩
    let Fu := Finset.univ.filter fun a : Fin (eObj X.obj).1.arity ↦ tg'.1.1.1.toFun (some ⟨a⟩) = some u
    obtain ⟨⟨i₀, hi0F, hmin⟩, -⟩ := exists_min_max jm.1 Fu
      ⟨i.down, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩ (fun a ha ↦ by
        have h := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj Y.obj).1 ↦ f.toFun (some ⟨a⟩)) htg'_comp
        change (phiHomTens Y hY q').1.1.1.toFun (tg'.1.1.1.toFun (some ⟨a⟩)) = α.toFun (some ⟨a⟩) at h
        rw [(Finset.mem_filter.1 ha).2] at h; simpa [phiHomTens, u] using h.symm)
    have hi0u : tg'.1.1.1.toFun (some ⟨i₀⟩) = some u := (Finset.mem_filter.1 hi0F).2
    have h1 := (tg'.2.2 u).2.1 ⟨i₀⟩ hi0u (fun a ha ↦ by
      have hle' := hmin a.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
      obtain ⟨p, p', hp, hp', _, himp⟩ := (htg'_le ⟨i₀⟩ a).1 hle'
      rw [hi0u] at hp; rw [ha] at hp'
      exact himp (Option.some.inj (hp.symm.trans hp')))
    have hv1 : (xC₁ ⟨i₀⟩).val = 1 := by
      have h := congrArg Fin.val h1; rw [htg'_lam] at h
      change (blockC₁ Y hY q' (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2).val =
        (xC₁ ⟨i₀⟩).val at h
      dsimp only [u] at h; rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))] at h; simp [blockC₁, jm.2, hne0] at h; exact h.symm
    have hi0α : α.toFun (some ⟨i₀⟩) = some jm.1 := by
      have h := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj Y.obj).1 ↦ f.toFun (some ⟨i₀⟩)) htg'_comp
      change (phiHomTens Y hY q').1.1.1.toFun (tg'.1.1.1.toFun (some ⟨i₀⟩)) = α.toFun (some ⟨i₀⟩) at h
      rw [hi0u] at h; simpa [phiHomTens, u] using h.symm
    have hlei : le ⟨i₀⟩ i := hmin i.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
    by_cases heq : ⟨i₀⟩ = i
    · rw [heq, hc1] at hv1; simp at hv1
    · have hm := hfiber_mono jm.1 ⟨i₀⟩ i hi0α hi hlei heq
      have hv := Fin.le_def.1 (hxValid ⟨i₀⟩).1; rw [hc1] at hm; omega
  have htg'_region2 : ∀ (jm : MCoords Y hY) (i : ULift.{u} (Fin (eObj X.obj).1.arity)),
      α.toFun (some i) = some jm.1 → xC₂ i = 2 →
      tg'.1.1.1.toFun (some i) =
        some ⟨finSigmaFinEquiv ⟨jm.1.down,
          ⟨(AsSmall.down.obj (q' jm)).unop.len + 1, by simp [blockLen, jm.2]⟩⟩⟩ := by
    intro jm i hi hc2
    obtain ⟨t, ht⟩ := htg'_some i jm.1 hi
    suffices htL : t.val = (AsSmall.down.obj (q' jm)).unop.len + 1 by
      rw [ht]; apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v))); exact Sigma.ext rfl (heq_of_eq (Fin.ext htL))
    by_contra hneL
    let u : ULift.{u} (Fin (phiObjTens Y hY q').1.arity) := ⟨finSigmaFinEquiv ⟨jm.1.down, t⟩⟩
    let Fu := Finset.univ.filter fun a : Fin (eObj X.obj).1.arity ↦ tg'.1.1.1.toFun (some ⟨a⟩) = some u
    obtain ⟨-, ⟨i₁, hi1F, hmax⟩⟩ := exists_min_max jm.1 Fu
      ⟨i.down, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩ (fun a ha ↦ by
        have h := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj Y.obj).1 ↦ f.toFun (some ⟨a⟩)) htg'_comp
        change (phiHomTens Y hY q').1.1.1.toFun (tg'.1.1.1.toFun (some ⟨a⟩)) = α.toFun (some ⟨a⟩) at h
        rw [(Finset.mem_filter.1 ha).2] at h; simpa [phiHomTens, u] using h.symm)
    have hi1u : tg'.1.1.1.toFun (some ⟨i₁⟩) = some u := (Finset.mem_filter.1 hi1F).2
    have h1 := (tg'.2.2 u).2.2.1 ⟨i₁⟩ hi1u (fun a ha ↦ by
      have hle' := hmax a.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
      obtain ⟨p, p', hp, hp', _, himp⟩ := (htg'_le a ⟨i₁⟩).1 hle'
      rw [ha] at hp; rw [hi1u] at hp'
      exact himp (Option.some.inj (hp.symm.trans hp')))
    have hv1 : (xC₂ ⟨i₁⟩).val = 1 := by
      have h := congrArg Fin.val h1; rw [htg'_lam] at h
      change (blockC₂ Y hY q' (finSigmaFinEquiv.symm u.down).1 (finSigmaFinEquiv.symm u.down).2).val =
        (xC₂ ⟨i₁⟩).val at h
      dsimp only [u] at h; rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))] at h
      have hjm : (⟨⟨jm.1.down⟩, jm.2⟩ : MCoords Y hY) = jm := by cases jm; rfl
      have hneL' : t.val ≠ (unop (ULift.down (q' jm))).len + 1 := hneL
      simp [blockC₂, jm.2, hjm, hneL'] at h; exact h.symm
    have hi1α : α.toFun (some ⟨i₁⟩) = some jm.1 := by
      have h := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj Y.obj).1 ↦ f.toFun (some ⟨i₁⟩)) htg'_comp
      change (phiHomTens Y hY q').1.1.1.toFun (tg'.1.1.1.toFun (some ⟨i₁⟩)) = α.toFun (some ⟨i₁⟩) at h
      rw [hi1u] at h; simpa [phiHomTens, u] using h.symm
    have hlei : le i ⟨i₁⟩ := hmax i.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
    by_cases heq : i = ⟨i₁⟩
    · rw [← heq, hc2] at hv1; simp at hv1
    · have hm := hfiber_mono jm.1 i ⟨i₁⟩ hi hi1α hlei heq
      have hv := Fin.le_def.1 (hxValid ⟨i₁⟩).1; rw [hc2] at hm; omega
  -- For each `jm : MCoords Y hY`, extract the monotone map `Fin (midSet jm).card → Fin (len' + 2)`.
  let midVal (jm : MCoords Y hY) (r : Fin (midSet jm).card) :
      Fin ((AsSmall.down.obj (q' jm)).unop.len + 2) :=
    let a := (hmidRank_bij jm r).choose
    let ha : α.toFun (some ⟨a⟩) = some jm.1 := (Finset.mem_filter.1 (show a ∈ initMidSet Y hY X hX f jm from (hmidRank_bij jm r).choose_spec.1.1)).2.1
    Fin.cast (by simp [blockLen, jm.2]) (htg'_some ⟨a⟩ jm.1 ha).choose
  have hmidVal_mono (jm : MCoords Y hY) : ∀ r₁ r₂, r₁ ≤ r₂ → midVal jm r₁ ≤ midVal jm r₂ := by
    intro r₁ r₂ hr
    let a₁ := (hmidRank_bij jm r₁).choose
    let a₂ := (hmidRank_bij jm r₂).choose
    have ha1 := (hmidRank_bij jm r₁).choose_spec.1
    have ha2 := (hmidRank_bij jm r₂).choose_spec.1
    have hα1 : α.toFun (some ⟨a₁⟩) = some jm.1 := (Finset.mem_filter.1 (show a₁ ∈ initMidSet Y hY X hX f jm from ha1.1)).2.1
    have hα2 : α.toFun (some ⟨a₂⟩) = some jm.1 := (Finset.mem_filter.1 (show a₂ ∈ initMidSet Y hY X hX f jm from ha2.1)).2.1
    have hle12 : le ⟨a₁⟩ ⟨a₂⟩ := by
      rcases htf.1.2.2.2.2 ⟨a₁⟩ ⟨a₂⟩ jm.1 hα1 hα2 with h | h
      · exact h
      · by_cases heq : a₁ = a₂
        · rw [heq]; exact htf.1.2.1 ⟨a₂⟩ jm.1 hα2
        · have := (hmidRank_mono jm ⟨a₂⟩ ⟨a₁⟩ ha2.1 ha1.1 h).2 (fun e ↦ heq (congrArg ULift.down e).symm)
          rw [ha1.2, ha2.2] at this; have := Fin.le_def.1 hr; omega
    obtain ⟨p₁, p₂, hp1, hp2, hple, -⟩ := (htg'_le ⟨a₁⟩ ⟨a₂⟩).1 hle12
    have h1 := (htg'_some ⟨a₁⟩ jm.1 hα1).choose_spec
    have h2 := (htg'_some ⟨a₂⟩ jm.1 hα2).choose_spec
    have hp1' := Option.some.inj (hp1.symm.trans h1)
    have hp2' := Option.some.inj (hp2.symm.trans h2)
    have hle' := hple.2; rw [hp1', hp2'] at hle'; dsimp only at hle'; rw [Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q')), Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q'))] at hle'; exact Fin.le_def.2 hle'
  let θ₀ : q₀ ⟶ q' := fun jm ↦
    AsSmall.up.map (invCutCount (midVal jm) (hmidVal_mono jm)).op
  have hθ_eq (θ : q₀ ⟶ q') :
      g ≫ tensTwoIncl.map (phiMap Y hY θ) = g' ↔
        ∀ (jm : MCoords Y hY) (r : Fin (midSet jm).card),
          cutCount (AsSmall.down.map (θ jm)).unop r = midVal jm r := by
    constructor
    · intro hcomp_eq jm r
      have hαeq := congrArg (fun z : X ⟶ (phiObj Y hY q').obj ↦ (eHom _ _ z.1.1).1.1.1) hcomp_eq
      have hc := congrArg (fun t ↦ t.1.1) (hcomp g.1.1 (phiMap Y hY θ).hom.1.1)
      erw [hc] at hαeq
      let a := (hmidRank_bij jm r).choose
      have ha := (hmidRank_bij jm r).choose_spec.1
      have ha' : a ∈ initMidSet Y hY X hX f jm := ha.1
      dsimp only [initMidSet] at ha'
      have hαa : α.toFun (some ⟨a⟩) = some jm.1 := (Finset.mem_filter.1 ha').2.1
      have hac1 : xC₁ ⟨a⟩ = 1 := (Finset.mem_filter.1 ha').2.2.1
      have hne0 : xC₁ ⟨a⟩ ≠ 0 := by rw [hac1]; decide
      have hev := congrArg (fun f : (eObj X.obj).1 ⟶ (eObj (phiObj Y hY q').obj.obj).1 ↦ f.toFun (some ⟨a⟩)) hαeq
      dsimp only [g] at hev
      rw [eHom_initG, eHom_phiMap] at hev
      have hspec := (htg'_some ⟨a⟩ jm.1 hαa).choose_spec
      have hev' : (phiMapTens Y hY θ).1.1.1.toFun (mapEl ⟨a⟩) = tg'.1.1.1.toFun (some ⟨a⟩) := by
        let gTens : TensHom (eObj X.obj) (phiObjTens Y hY q₀) :=
          ⟨((α₀, le₀), lam₀), init_hgProp Y hY X hX f⟩
        have hcomp_both : ∀ {x y y' z z' : TensObj.{u}} (hy : y = y') (hz : z = z')
            (f1 : TensHom x y') (f2 : TensHom y' z') (f3 : TensHom x z) (k : ULift.{u} (Fin x.1.arity)),
            ((tensHomCastBoth rfl hy f1).1.1.1 ≫ (tensHomCastBoth hy hz f2).1.1.1).toFun (some k) =
              f3.1.1.1.toFun (some k) →
            (f1.1.1.1 ≫ f2.1.1.1).toFun (some k) = (tensHomCastBoth rfl hz.symm f3).1.1.1.toFun (some k) := by
          intro x y y' z z' hy hz f1 f2 f3 k hk; subst hy hz; exact hk
        exact hcomp_both h0 h1 gTens (phiMapTens Y hY θ) (eHom X.obj (phiObj Y hY q').obj.obj g'.1.1) ⟨a⟩ hev
      rw [hspec] at hev'
      have hev := hev'
      dsimp only [mapEl, initMapEl] at hev
      rw [hαa] at hev; dsimp only at hev; rw [dite_eq_left jm.2] at hev
      change (phiMapTens Y hY θ).1.1.1.toFun (if xC₁ ⟨a⟩ = 0 then _ else if _ : a ∈ midSet jm then _ else _) = _ at hev
      rw [ite_eq_right (fun h ↦ absurd h hne0), dite_eq_left ha.1] at hev
      dsimp only [phiMapTens] at hev
      rw [Option.map_some, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₀))] at hev
      dsimp only [phiMapIdx] at hev; rw [dite_eq_left jm.2] at hev
      have hval := congrArg ULift.down (Option.some.inj hev)
      have hsig := eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective hval)).2
      have hfin := congrArg Fin.val hsig
      dsimp only [midVal]
      have hjm : (⟨⟨jm.1.down⟩, jm.2⟩ : MCoords Y hY) = jm := by cases jm; rfl
      simp only [hjm] at hfin
      ext
      change (cutCount (AsSmall.down.map (θ jm)).unop r).val = _
      let φ : ⦋(AsSmall.down.obj (q' jm)).unop.len⦌ ⟶ ⦋(midSet jm).card⦌ :=
        (AsSmall.down.map (θ jm)).unop
      have hcut_eq : (cutMap φ ⟨midRank jm ⟨a⟩ + 1, by
          have := hmidRank_lt jm ⟨a⟩ ha.1; omega⟩).val =
          (cutCount φ r).val := by
        have hidx : (⟨midRank jm ⟨a⟩ + 1, by have := hmidRank_lt jm ⟨a⟩ ha.1; omega⟩ :
            Fin ((midSet jm).card + 2)) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (congrArg (· + 1) ha.2)
        rw [hidx, cutMap_mid]
      exact hcut_eq.symm.trans hfin
    · intro hcut
      apply Subtype.ext; refine Prod.ext ?_ (Subsingleton.elim _ _)
      apply (eHom _ _).injective; apply Subtype.ext; erw [hcomp]
      dsimp only [g]
      erw [eHom_initG, eHom_phiMap]
      let gTens : TensHom (eObj X.obj) (phiObjTens Y hY q₀) :=
        ⟨((α₀, le₀), lam₀), init_hgProp Y hY X hX f⟩
      suffices hmain :
          ((gTens.1.1.1 ≫ (phiMapTens Y hY θ).1.1.1,
            fun a b ↦ ∃ p p', gTens.1.1.1.toFun (some a) = some p ∧
              gTens.1.1.1.toFun (some b) = some p' ∧
              (phiMapTens Y hY θ).1.1.2 p p' ∧ (p = p' → gTens.1.1.2 a b)),
           (phiMapTens Y hY θ).1.2 ≫ gTens.1.2) = tg'.1 by
        have hlift : ∀ {x y y' z z' : TensObj.{u}} (hy : y = y') (hz : z = z')
            (f1 : TensHom x y') (f2 : TensHom y' z') (f3 : TensHom x z),
            ((f1.1.1.1 ≫ f2.1.1.1,
              fun a b ↦ ∃ p p', f1.1.1.1.toFun (some a) = some p ∧
                f1.1.1.1.toFun (some b) = some p' ∧
                f2.1.1.2 p p' ∧ (p = p' → f1.1.1.2 a b)),
             f2.1.2 ≫ f1.1.2) = (tensHomCastBoth rfl hz.symm f3).1 →
            (((tensHomCastBoth rfl hy f1).1.1.1 ≫ (tensHomCastBoth hy hz f2).1.1.1,
              fun a b ↦ ∃ p p', (tensHomCastBoth rfl hy f1).1.1.1.toFun (some a) = some p ∧
                (tensHomCastBoth rfl hy f1).1.1.1.toFun (some b) = some p' ∧
                (tensHomCastBoth hy hz f2).1.1.2 p p' ∧ (p = p' → (tensHomCastBoth rfl hy f1).1.1.2 a b)),
             (tensHomCastBoth hy hz f2).1.2 ≫ (tensHomCastBoth rfl hy f1).1.2) = f3.1 := by
          intro x y y' z z' hy hz f1 f2 f3 hf; subst hy hz; exact hf
        exact hlift h0 h1 gTens (phiMapTens Y hY θ) (eHom X.obj (phiObj Y hY q').obj.obj g'.1.1) hmain
      have hαeq : α₀ ≫ (phiMapTens Y hY θ).1.1.1 = tg'.1.1.1 := by
        apply Pointed.Hom.ext; funext a; cases a with
        | none => exact tg'.1.1.1.map_point.symm
        | some i =>
          change (phiMapTens Y hY θ).1.1.1.toFun (mapEl i) = tg'.1.1.1.toFun (some i)
          cases hαi : α.toFun (some i) with
          | none =>
            dsimp only [mapEl]
            rw [initMapEl_of_none Y hY X hX f hαi, htg'_none i hαi]
            exact (phiMapTens Y hY θ).1.1.1.map_point
          | some j =>
            by_cases hm : yC₁ Y hY j ≠ yC₂ Y hY j
            · let jm : MCoords Y hY := ⟨j, hm⟩
              dsimp only [mapEl, initMapEl]; rw [hαi]; dsimp only; rw [dite_eq_left hm]
              change (phiMapTens Y hY θ).1.1.1.toFun
                (if xC₁ i = 0 then _ else if _ : i.down ∈ midSet jm then _ else _) = _
              split_ifs with h0i hmidi
              · rw [htg'_region0 jm i hαi h0i]
                dsimp only [phiMapTens]
                rw [Option.map_some, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₀))]
                dsimp only [phiMapIdx]; rw [dite_eq_left hm]
                apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v)))
                exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [cutMap_zero])))
              · let r : Fin (midSet jm).card := ⟨midRank jm i, hmidRank_lt jm i hmidi⟩
                have ha_eq : (hmidRank_bij jm r).choose = i.down :=
                  ((hmidRank_bij jm r).unique ⟨hmidi, rfl⟩ (hmidRank_bij jm r).choose_spec.1).symm
                have hspec := (htg'_some i j hαi).choose_spec
                rw [hspec]
                dsimp only [phiMapTens]
                rw [Option.map_some, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₀))]
                dsimp only [phiMapIdx]; rw [dite_eq_left hm]
                apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v)))
                refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
                have hcr := congrArg Fin.val (hcut jm r)
                dsimp only [midVal] at hcr
                have hch : ((htg'_some ⟨(hmidRank_bij jm r).choose⟩ jm.1
                    (Finset.mem_filter.1 (show (hmidRank_bij jm r).choose ∈ initMidSet Y hY X hX f jm from
                      (hmidRank_bij jm r).choose_spec.1.1)).2.1).choose).val =
                    ((htg'_some i j hαi).choose).val := by
                  have hch_eq : (⟨(hmidRank_bij jm r).choose⟩ : ULift.{u} (Fin (eObj X.obj).1.arity)) = i :=
                    ULift.ext ha_eq
                  have h1' := (htg'_some ⟨(hmidRank_bij jm r).choose⟩ jm.1
                    (Finset.mem_filter.1 (show (hmidRank_bij jm r).choose ∈ initMidSet Y hY X hX f jm from
                      (hmidRank_bij jm r).choose_spec.1.1)).2.1).choose_spec
                  have h1'' : tg'.1.1.1.toFun (some i) =
                      some ⟨finSigmaFinEquiv ⟨jm.1.down,
                        (htg'_some ⟨(hmidRank_bij jm r).choose⟩ jm.1
                          (Finset.mem_filter.1 (show (hmidRank_bij jm r).choose ∈ initMidSet Y hY X hX f jm from
                            (hmidRank_bij jm r).choose_spec.1.1)).2.1).choose⟩⟩ := by
                    rw [← hch_eq]; exact h1'
                  have := congrArg ULift.down (Option.some.inj (h1''.symm.trans hspec))
                  exact congrArg Fin.val (eq_of_heq (Sigma.ext_iff.1 (finSigmaFinEquiv.injective this)).2)
                cases j
                let φ : ⦋(AsSmall.down.obj (q' jm)).unop.len⦌ ⟶ ⦋(midSet jm).card⦌ :=
                  (AsSmall.down.map (θ jm)).unop
                change (cutMap φ ⟨r.val + 1, by omega⟩).val = _
                rw [cutMap_mid]
                exact hcr.trans hch
              · have hc2i : xC₂ i = 2 :=
                  xC₂_eq_two_of_ne_zero_not_mid (hxValid i).1 (hxValid i).2 h0i fun ⟨hc1, hc2⟩ ↦
                    hmidi (by dsimp only [midSet, initMidSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hαi, hc1, hc2⟩)
                rw [htg'_region2 jm i hαi hc2i]
                dsimp only [phiMapTens]
                rw [Option.map_some, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₀))]
                dsimp only [phiMapIdx]; rw [dite_eq_left hm]
                apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v)))
                refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
                cases j
                let φ : ⦋(AsSmall.down.obj (q' jm)).unop.len⦌ ⟶ ⦋(midSet jm).card⦌ :=
                  (AsSmall.down.map (θ jm)).unop
                change (cutMap φ (Fin.last _)).val = _
                rw [cutMap_last]; rfl
            · obtain ⟨t, ht⟩ := htg'_some i j hαi
              have ht0 : t.val = 0 := by have := t.isLt; simp only [blockLen, hm, ↓reduceDIte] at this; omega
              rw [ht]; dsimp only [mapEl, initMapEl]; rw [hαi]; dsimp only; rw [dite_eq_right hm]
              dsimp only [phiMapTens]
              rw [Option.map_some, Equiv.symm_apply_apply (e := @finSigmaFinEquiv _ (blockLen Y hY q₀))]
              dsimp only [phiMapIdx]; rw [dite_eq_right hm]
              apply congrArg (fun v ↦ some (ULift.up (finSigmaFinEquiv v)))
              exact Sigma.ext rfl (heq_of_eq (Fin.ext ht0.symm))
      refine Prod.ext (Prod.ext hαeq ?_) ?_
      · funext a b; apply propext; constructor
        · rintro ⟨p, p', hp, hp', hle', himp⟩
          have hab : le a b := by
            have hcomp_g := congrArg (fun z : X ⟶ Y ↦ (eHom _ _ z.1.1).1.1.2) hgf
            erw [congrArg (fun t ↦ t.1.2) (hcomp g.1.1 (phiHom Y hY q₀).1.1)] at hcomp_g
            have hfst : (finSigmaFinEquiv.symm p.down).1 = (finSigmaFinEquiv.symm p'.down).1 := by
              have h1' : finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm p.down).1, _⟩ =
                  finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm p'.down).1, _⟩ := by
                simpa [phiMapTens] using hle'.1
              exact congrArg Sigma.fst (finSigmaFinEquiv.injective h1')
            have h1 := congrFun (congrFun hcomp_g.symm a) b
            dsimp only [g] at h1
            rw [eHom_initG, eHom_phiHom] at h1
            have hcast := (tensHomCastBoth_comp_left_eq h0 gTens (phiHomTens Y hY q₀)).1
            have h1' : le a b ↔ ∃ q₁ q₂, α₀.toFun (some a) = some q₁ ∧ α₀.toFun (some b) = some q₂ ∧
                (phiHomTens Y hY q₀).1.1.2 q₁ q₂ ∧ (q₁ = q₂ → le₀ a b) := by
              have hcast2 := congrFun (congrFun (congrArg Prod.snd hcast) a) b
              exact iff_of_eq (h1.trans hcast2)
            exact h1'.2 ⟨p, p', hp, hp', ⟨hfst, hle'.2⟩, himp⟩
          obtain ⟨q₁, q₂, hq1, hq2, _, himp'⟩ := (htg'_le a b).1 hab
          have hqeq : q₁ = q₂ := by
            have ha' : (phiMapTens Y hY θ).1.1.1.toFun (some p) = some q₁ := by
              rw [← hq1, ← hαeq]; change _ = (phiMapTens Y hY θ).1.1.1.toFun (α₀.toFun (some a)); rw [hp]
            have hb' : (phiMapTens Y hY θ).1.1.1.toFun (some p') = some q₂ := by
              rw [← hq2, ← hαeq]; change _ = (phiMapTens Y hY θ).1.1.1.toFun (α₀.toFun (some b)); rw [hp']
            exact Option.some.inj (ha'.symm.trans (hle'.1.trans hb'))
          exact himp' hqeq
        · intro htg_ab
          obtain ⟨u, ha', hb'⟩ := tg'.2.1.1 a b htg_ab
          have hab : le a b := (htg'_le a b).2 ⟨u, u, ha', hb', ⟨rfl, le_rfl⟩, fun _ ↦ htg_ab⟩
          have h1 := congrFun (congrFun (congrArg (fun z : X ⟶ Y ↦ (eHom _ _ z.1.1).1.1.2) hgf).symm a) b
          erw [congrArg (fun t ↦ t.1.2) (hcomp g.1.1 (phiHom Y hY q₀).1.1)] at h1
          dsimp only [g] at h1
          rw [eHom_initG, eHom_phiHom] at h1
          have hcast := (tensHomCastBoth_comp_left_eq h0 gTens (phiHomTens Y hY q₀)).1
          have h1' : le a b ↔ ∃ q₁ q₂, α₀.toFun (some a) = some q₁ ∧ α₀.toFun (some b) = some q₂ ∧
              (phiHomTens Y hY q₀).1.1.2 q₁ q₂ ∧ (q₁ = q₂ → le₀ a b) := by
            have hcast2 := congrFun (congrFun (congrArg Prod.snd hcast) a) b
            exact iff_of_eq (h1.trans hcast2)
          obtain ⟨p, p', hp, hp', hle', himp⟩ := h1'.1 hab
          refine ⟨p, p', hp, hp', ⟨?_, hle'.2⟩, himp⟩
          have hpa : (phiMapTens Y hY θ).1.1.1.toFun (some p) = some u := by
            rw [← ha', ← hαeq]; change _ = (phiMapTens Y hY θ).1.1.1.toFun (α₀.toFun (some a)); rw [hp]
          have hpb : (phiMapTens Y hY θ).1.1.1.toFun (some p') = some u := by
            rw [← hb', ← hαeq]; change _ = (phiMapTens Y hY θ).1.1.1.toFun (α₀.toFun (some b)); rw [hp']
          exact hpa.trans hpb.symm
      · ext z; change (lam₀.toOrderHom z).val = (tg'.1.2.toOrderHom z).val
        rw [hlam₀, htg'_lam]
  refine ⟨θ₀, (hθ_eq θ₀).2 fun jm r ↦ cutCount_invCutCount (midVal jm) (hmidVal_mono jm) r, fun θ hθ ↦ ?_⟩
  funext jm
  have h1 := (hθ_eq θ).1 hθ jm
  have h2 := invCutCount_unique (midVal jm) (hmidVal_mono jm) (AsSmall.down.map (θ jm)).unop h1
  exact congrArg (fun m ↦ AsSmall.up.map m.op) h2

end InitFact

theorem hasInitialFactorizations_phiFunctor
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    HasInitialFactorizations (tensZeroObjProp Tens eObj eHom hid hcomp) (phiFunctor Y hY) := by
  intro X hX f
  exact ⟨initQ₀ Y hY X hX f,
    initG Y hY X hX f,
    init_hgf Y hY X hX f,
    init_unique Y hY X hX f⟩

/-- Cofinality of `phiFunctor Y hY` into `commaLink`. -/
theorem isCofinal_toLink_phiFunctor
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    IsCofinal (relToLink (P := tensZeroObjProp Tens eObj eHom hid hcomp) (d := Y) (phiFunctor Y hY)) :=
  isCofinal_relToLink_of_hasInitialFactorizations (phiFunctor Y hY)
    (hasInitialFactorizations_phiFunctor Y hY)

/-- Canonical shape `K_Y` (either `Δ[0]` or `deltaOpU`) and cofinal map into `commaLink`. -/
theorem exists_cofinal_commaLink
    (Y : TensSuccCat Tens eObj eHom hid hcomp) (hY : Y.fiber = ⟨1⟩) :
    (∃ (_hE : IsEmpty (MCoords Y hY)),
      ∃ (u : (Δ[0] : SSet.{u}) ⟶ commaLink (tensZeroObjProp Tens eObj eHom hid hcomp) (nerveVertex Y)),
        IsCofinal u ∧
        simplicialJoinBifunctor.map (u ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          linkEvaluation (fullSubcategory (nerve (TensSuccCat Tens eObj eHom hid hcomp))
            (tensZeroObjProp Tens eObj eHom hid hcomp)).ι (SSet.yonedaEquiv.symm (nerveVertex Y)) =
          (simplicialJoinStdIso 0 0).hom ≫ nerveEdge (phiHom Y hY (@isEmptyElim (MCoords Y hY) _hE _))) ∨
    (Nonempty (MCoords Y hY) ∧
      ∃ (u : deltaOpU.{u} ⟶ commaLink (tensZeroObjProp Tens eObj eHom hid hcomp) (nerveVertex Y)),
        IsCofinal u ∧
        simplicialJoinBifunctor.map (u ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          linkEvaluation (fullSubcategory (nerve (TensSuccCat Tens eObj eHom hid hcomp))
            (tensZeroObjProp Tens eObj eHom hid hcomp)).ι (SSet.yonedaEquiv.symm (nerveVertex Y)) =
          relCostructuredCone (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) (MCoords Y hY) ⋙ phiFunctor Y hY)) := by
  by_cases hne : Nonempty (MCoords Y hY)
  · right
    refine ⟨hne, relToLink (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) (MCoords Y hY) ⋙ phiFunctor Y hY), ?_, ?_⟩
    · have h1 : relToLink (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) (MCoords Y hY) ⋙ phiFunctor Y hY) =
          nerveMap (piDiag (AsSmall.{u} SimplexCategoryᵒᵖ) (MCoords Y hY)) ≫
            relToLink (phiFunctor Y hY) := (nerveMap_relToLink _ _).symm
      rw [h1]
      exact isCofinal_piDiag_deltaOp.comp (isCofinal_toLink_phiFunctor Y hY)
    · exact relToLink_evaluation _
  · left
    have hE : IsEmpty (MCoords Y hY) := not_nonempty_iff.1 hne
    let pt : (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) := @isEmptyElim (MCoords Y hY) hE _
    let ptFun : Discrete PUnit.{u + 1} ⥤ (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ) :=
      (Functor.const _).obj pt
    have hIso : IsIso (SSet.const (nerveVertex pt) : (Δ[0] : SSet.{u}) ⟶
        nerve (MCoords Y hY → AsSmall.{u} SimplexCategoryᵒᵖ)) := by
      refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
      ext n x
      refine ComposableArrows.ext (fun i ↦ funext fun j ↦ hE.elim j) (fun i hi ↦ funext fun j ↦ hE.elim j)
    refine ⟨hE, SSet.const (nerveVertex pt) ≫ relToLink (phiFunctor Y hY),
      (isCofinal_of_isIso _).comp (isCofinal_toLink_phiFunctor Y hY), ?_⟩
    have hconst : (SSet.const (nerveVertex pt) : (Δ[0] : SSet.{u}) ⟶ _) =
        (SSet.const (nerveVertex (Discrete.mk PUnit.unit)) : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete PUnit.{u + 1})) ≫
          nerveMap ptFun := by
      rw [SSet.const_comp]; rfl
    have hprod_id : ∀ {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C),
        (f ≫ g) ×ₘ 𝟙 (Δ[0] : SSet.{u}) = (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (g ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      intro A B C f g; ext; simp
    rw [hconst, Category.assoc, nerveMap_relToLink, hprod_id, Functor.map_comp, Category.assoc,
      relToLink_evaluation]
    apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
    rw [Iso.inv_hom_id_assoc]
    let u0 : (Δ[1] : SSet.{u}) ⟶ nerve (Join (Discrete PUnit.{u + 1}) RelPt.{u}) :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          ((SSet.const (nerveVertex (Discrete.mk PUnit.unit)) :
            (Δ[0] : SSet.{u}) ⟶ nerve (Discrete PUnit.{u + 1})) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        relJoinPt (Discrete PUnit.{u + 1})
    have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inl]
      exact congrArg SSet.stdSimplex.map (by decide)
    have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inr]
      exact congrArg SSet.stdSimplex.map (by decide)
    have hu0_0 : (SSet.yonedaEquiv u0).obj 0 = Join.left (Discrete.mk PUnit.unit) := by
      have h : SSet.stdSimplex.δ (1 : Fin 2) ≫ u0 =
          SSet.const (nerveVertex (Join.left (Discrete.mk PUnit.unit))) := by
        dsimp only [u0]
        rw [← Category.assoc, ← Category.assoc, hδ1,
          simplicialJoinInl_naturality, Category.assoc, inl_relJoinPt, SSet.const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
      have h' := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ nerve (Join (Discrete PUnit.{u + 1}) RelPt.{u}) ↦
        (SSet.yonedaEquiv m).obj 0) h
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
      exact h'
    have hu0_1 : (SSet.yonedaEquiv u0).obj 1 = Join.right relPt := by
      have h : SSet.stdSimplex.δ (0 : Fin 2) ≫ u0 =
          SSet.const (nerveVertex (Join.right relPt)) := by
        dsimp only [u0]
        rw [← Category.assoc, ← Category.assoc, hδ0,
          simplicialJoinInr_naturality, Category.assoc, Category.id_comp, inr_relJoinPt]
      have h' := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ nerve (Join (Discrete PUnit.{u + 1}) RelPt.{u}) ↦
        (SSet.yonedaEquiv m).obj 0) h
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
      exact h'
    let eJoin : (Join.left (Discrete.mk PUnit.unit) : Join (Discrete PUnit.{u + 1}) RelPt.{u}) ⟶
        Join.right relPt := PUnit.unit
    have hu0 : u0 = nerveEdge eJoin := by
      apply SSet.yonedaEquiv.injective
      rw [HigherToposTheory.yonedaEquiv_nerveEdge]
      refine ComposableArrows.ext (fun i ↦ by fin_cases i; exact hu0_0; exact hu0_1) (fun i hi ↦ ?_)
      have hi0 : i = 0 := by dsimp at hi; omega
      subst hi0
      have hsub : Subsingleton ((SSet.yonedaEquiv u0).obj ⟨0, by omega⟩ ⟶
          (SSet.yonedaEquiv u0).obj ⟨0 + 1, by omega⟩) := by
        change Subsingleton ((SSet.yonedaEquiv u0).obj 0 ⟶ (SSet.yonedaEquiv u0).obj 1)
        rw [hu0_0, hu0_1]
        exact inferInstanceAs (Subsingleton PUnit.{u + 1})
      exact hsub.elim _ _
    change u0 ≫ nerveMap (relJoinFunctor (ptFun ⋙ phiFunctor Y hY)) =
      nerveEdge (phiHom Y hY pt)
    rw [hu0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, HigherToposTheory.yonedaEquiv_nerveEdge,
      HigherToposTheory.yonedaEquiv_nerveEdge]
    refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
    have hi0 : i = 0 := by dsimp at hi; omega
    subst hi0
    change phiHom Y hY pt = eqToHom rfl ≫ phiHom Y hY pt ≫ eqToHom rfl; simp

end FiberOneCofinality

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
