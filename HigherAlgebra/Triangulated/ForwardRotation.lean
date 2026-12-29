module

public import HigherAlgebra.Triangulated.Axioms

/-!
# Fewer axioms for a triangulated category

Let `T` be a fully faithful functor from a preadditive category to itself, and let `S` be a class of
diagrams `X ⟶ Y ⟶ Z ⟶ T X`. The axioms of a triangulated category ask that the rotation of a
diagram is a triangle exactly when the diagram is. They ask for the octahedral axiom for all choices
of the three triangles. We show that it is enough to rotate in one direction and to have the
octahedral axiom for one choice of the three triangles.

The main point is that two triangles with the same first map are isomorphic. If `e` is an
endomorphism of a triangle which is the identity on the first two objects, then the square of
`e - 1` is zero on the third object. So `e` is an isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

namespace HigherAlgebra.Triangulated

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- The axioms that do not mention the octahedron or the converse of rotation. -/
private structure ForwardAxioms (T : D ⥤ D)
    (S : ∀ ⦃X Y Z : D⦄, (X ⟶ Y) → (Y ⟶ Z) → (Z ⟶ T.obj X) → Prop) : Prop where
  exists_triangle : ∀ (X Y : D) (f : X ⟶ Y), ∃ (Z : D) (g : Y ⟶ Z) (h : Z ⟶ T.obj X), S f g h
  of_iso : ∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
    f ≫ b.hom = a.hom ≫ f' → g ≫ c.hom = b.hom ≫ g' → h ≫ T.map a.hom = c.hom ≫ h' →
      S f g h → S f' g' h'
  rotate : ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X), S f g h → S g h (-T.map f)
  exists_map : ∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ⟶ X') (b : Y ⟶ Y'),
    S f g h → S f' g' h' → f ≫ b = a ≫ f' →
      ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ h ≫ T.map a = c ≫ h'
  exists_id : ∀ V : D, ∃ (O : D) (f : O ⟶ V) (h : V ⟶ T.obj O), IsZero O ∧ S f (𝟙 V) h

namespace ForwardAxioms

variable {T : D ⥤ D} {S : ∀ ⦃X Y Z : D⦄, (X ⟶ Y) → (Y ⟶ Z) → (Z ⟶ T.obj X) → Prop}
  {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ T.obj X}

private theorem exists_eq_comp (H : ForwardAxioms T S) (t : S f g h) {V : D} (x : Z ⟶ V)
    (hx : g ≫ x = 0) : ∃ y, x = h ≫ y := by
  obtain ⟨O, i, h₀, hO, t₀⟩ := H.exists_id V
  obtain ⟨c, hc, -⟩ := H.exists_map _ _ _ _ _ _ _ _ _ _ _ _ (0 : Y ⟶ O) x
    (H.rotate _ _ _ _ _ _ t) t₀ (by rw [hx, zero_comp])
  exact ⟨c, by rw [hc, Category.comp_id]⟩

private theorem isIso_of_comp_eq (H : ForwardAxioms T S) (t : S f g h) {e : Z ⟶ Z}
    (h₁ : g ≫ e = g) (h₂ : e ≫ h = h) : IsIso e := by
  obtain ⟨y, hy⟩ := H.exists_eq_comp t (e - 𝟙 Z)
    (by rw [Preadditive.comp_sub, h₁, Category.comp_id, sub_self])
  have k : (e - 𝟙 Z) ≫ (e - 𝟙 Z) = 0 := by
    nth_rw 2 [hy]
    rw [← Category.assoc, Preadditive.sub_comp, h₂, Category.id_comp, sub_self, zero_comp]
  have k₁ : e ≫ (𝟙 Z + 𝟙 Z - e) = 𝟙 Z - (e - 𝟙 Z) ≫ (e - 𝟙 Z) := by
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_add, Category.comp_id,
      Category.id_comp]
    abel
  have k₂ : (𝟙 Z + 𝟙 Z - e) ≫ e = 𝟙 Z - (e - 𝟙 Z) ≫ (e - 𝟙 Z) := by
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp, Category.comp_id,
      Category.id_comp]
    abel
  exact ⟨𝟙 Z + 𝟙 Z - e, by rw [k₁, k, sub_zero], by rw [k₂, k, sub_zero]⟩

private theorem exists_iso (H : ForwardAxioms T S) (t : S f g h) {Z' : D} {g' : Y ⟶ Z'}
    {h' : Z' ⟶ T.obj X} (t' : S f g' h') : ∃ c : Z ≅ Z', g ≫ c.hom = g' ∧ h = c.hom ≫ h' := by
  obtain ⟨c, c₁, c₂⟩ := H.exists_map _ _ _ _ _ _ _ _ _ _ _ _ (𝟙 X) (𝟙 Y) t t' (by simp)
  obtain ⟨d, d₁, d₂⟩ := H.exists_map _ _ _ _ _ _ _ _ _ _ _ _ (𝟙 X) (𝟙 Y) t' t (by simp)
  rw [Category.id_comp] at c₁ d₁
  rw [T.map_id, Category.comp_id] at c₂ d₂
  have := H.isIso_of_comp_eq t (e := c ≫ d) (by rw [reassoc_of% c₁, d₁])
    (by rw [Category.assoc, ← d₂, ← c₂])
  have := H.isIso_of_comp_eq t' (e := d ≫ c) (by rw [reassoc_of% d₁, c₁])
    (by rw [Category.assoc, ← c₂, ← d₂])
  have : Mono c := mono_of_mono c d
  have : IsSplitEpi c := ⟨⟨inv (d ≫ c) ≫ d, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have := isIso_of_mono_of_isSplitEpi c
  exact ⟨asIso c, c₁, c₂⟩

private theorem of_rotate [T.Full] [T.Faithful] (H : ForwardAxioms T S)
    (t : S g h (-T.map f)) : S f g h := by
  obtain ⟨Z', g', h', t'⟩ := H.exists_triangle X Y f
  obtain ⟨c, c₁, c₂⟩ := H.exists_iso (H.rotate _ _ _ _ _ _ (H.rotate _ _ _ _ _ _ t))
    (H.rotate _ _ _ _ _ _ (H.rotate _ _ _ _ _ _ (H.rotate _ _ _ _ _ _ t')))
  obtain ⟨e, he⟩ : ∃ e : Z ≅ Z', T.map e.hom = c.hom := ⟨T.preimageIso c, by simp⟩
  rw [← he, Preadditive.neg_comp, neg_inj, ← T.map_comp] at c₁
  rw [← he, Preadditive.comp_neg, neg_inj, ← T.map_comp] at c₂
  refine H.of_iso _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl X) (Iso.refl Y) e.symm (by simp) ?_ ?_ t'
  · simp [← T.map_injective c₁]
  · simp [T.map_injective c₂]

private theorem contractible [HasZeroObject D] [T.Full] [T.Faithful] (H : ForwardAxioms T S)
    (X : D) : S (𝟙 X) (0 : X ⟶ 0) (0 : 0 ⟶ T.obj X) := by
  obtain ⟨O, i, h, hO, t⟩ := H.exists_id X
  have hT : IsZero (T.obj O) := by
    rw [IsZero.iff_id_eq_zero, ← T.map_preimage (0 : T.obj O ⟶ T.obj O), ← T.map_id]
    exact congrArg _ (hO.eq_of_src _ _)
  exact H.of_iso _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl X) (Iso.refl X) (hT.iso (isZero_zero D))
    (by simp) ((isZero_zero D).eq_of_tgt _ _) (hT.eq_of_src _ _) (H.rotate _ _ _ _ _ _ t)

end ForwardAxioms

/-- Let `T` be a fully faithful functor from `D` to itself. The axioms of a triangulated category
for `T` and `S` follow from these conditions: every map is the first map of a triangle, triangles
are invariant under isomorphisms, the rotation of a triangle is a triangle, maps between first maps
extend to triangles, every object `V` has a triangle `0 ⟶ V ⟶ V`, and the octahedral axiom holds for
some choice of the three triangles. -/
theorem triangulationAxioms_of_forward_rotation [HasZeroObject D] (T : D ⥤ D) [T.Full] [T.Faithful]
    (S : ∀ ⦃X Y Z : D⦄, (X ⟶ Y) → (Y ⟶ Z) → (Z ⟶ T.obj X) → Prop)
    (exists_triangle : ∀ (X Y : D) (f : X ⟶ Y),
      ∃ (Z : D) (g : Y ⟶ Z) (h : Z ⟶ T.obj X), S f g h)
    (of_iso : ∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
      (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
      f ≫ b.hom = a.hom ≫ f' → g ≫ c.hom = b.hom ≫ g' → h ≫ T.map a.hom = c.hom ≫ h' →
        S f g h → S f' g' h')
    (rotate : ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X),
      S f g h → S g h (-T.map f))
    (exists_map : ∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
      (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ⟶ X') (b : Y ⟶ Y'),
      S f g h → S f' g' h' → f ≫ b = a ≫ f' →
        ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ h ≫ T.map a = c ≫ h')
    (exists_id : ∀ V : D, ∃ (O : D) (f : O ⟶ V) (h : V ⟶ T.obj O), IsZero O ∧ S f (𝟙 V) h)
    (exists_octahedron : ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z),
      ∃ (U V W : D) (u : Y ⟶ U) (d : U ⟶ T.obj X) (v : Z ⟶ V) (d' : V ⟶ T.obj Y) (w : Z ⟶ W)
        (d'' : W ⟶ T.obj X) (φ : U ⟶ W) (ψ : W ⟶ V),
        S f u d ∧ S g v d' ∧ S (f ≫ g) w d'' ∧ S φ ψ (d' ≫ T.map u) ∧
          u ≫ φ = g ≫ w ∧ φ ≫ d'' = d ∧ w ≫ ψ = v ∧ ψ ≫ d' = d'' ≫ T.map f) :
    TriangulationAxioms T S := by
  have H : ForwardAxioms T S := ⟨exists_triangle, of_iso, rotate, exists_map, exists_id⟩
  refine ⟨exists_triangle, of_iso, H.contractible,
    fun X Y Z f g h => ⟨rotate _ _ _ _ _ _, H.of_rotate⟩, exists_map, ?_⟩
  intro X Y Z U V W f u d g v d' w d'' t₁ t₂ t₃
  obtain ⟨U₀, V₀, W₀, u₀, d₀, v₀, d₀', w₀, d₀'', φ, ψ, s₁, s₂, s₃, s, e₁, e₂, e₃, e₄⟩ :=
    exists_octahedron X Y Z f g
  obtain ⟨α, rfl, rfl⟩ := H.exists_iso s₁ t₁
  obtain ⟨β, rfl, rfl⟩ := H.exists_iso s₂ t₂
  obtain ⟨γ, rfl, rfl⟩ := H.exists_iso s₃ t₃
  refine ⟨α.inv ≫ φ ≫ γ.hom, γ.inv ≫ ψ ≫ β.hom, d' ≫ T.map (u₀ ≫ α.hom), ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact of_iso _ _ _ _ _ _ _ _ _ _ _ _ α γ β (by simp) (by simp) (by simp) s
  · simp [reassoc_of% e₁]
  · simp [e₂]
  · simp [reassoc_of% e₃]
  · simp [e₄]

end HigherAlgebra.Triangulated
