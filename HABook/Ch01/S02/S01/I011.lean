module

public import HASpec.Ch01.S02.S01.I011
import HigherAlgebra.Stable.HeartFunctors
import HigherAlgebra.Stable.TruncationSequence

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable
open scoped Simplicial

universe u

namespace HABook

variable {C : SSet.{u}} [C.Quasicategory] {P Q P₀ Q₀ : ObjectProperty C.HomotopyCategory}
  {π π' : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{u})}

omit [C.Quasicategory] in
/-- Double truncations, written with the classes `P₀ = P` and `Q₀ = Q`. -/
private theorem isDoubleTruncation_iff (hP : P₀ = P) (hQ : Q₀ = Q) :
    IsDoubleTruncation P Q π ↔
      ∃ (τle : C ⟶ (fullSubcategory C Q₀ : SSet.{u})) (τge : C ⟶ (fullSubcategory C P₀ : SSet.{u})),
        IsQuasicategoryLeftAdjoint τle (fullSubcategory C Q₀).ι ∧
          IsQuasicategoryLeftAdjoint (fullSubcategory C P₀).ι τge ∧
            π ≫ (fullSubcategory C (P ⊓ Q)).ι =
              (τge ≫ (fullSubcategory C P₀).ι) ≫ τle ≫ (fullSubcategory C Q₀).ι := by
  subst hP hQ
  rfl

/-- The two orders of truncation, written with the classes `P₀ = P` and `Q₀ = Q`. -/
private theorem areHomotopic_of_exchange (hC : IsStable C) (h : IsTStructure P Q) (hP : P₀ = P)
    (hQ : Q₀ = Q) (hπ : IsDoubleTruncation P Q π)
    {τle : C ⟶ (fullSubcategory C Q₀ : SSet.{u})} {τge : C ⟶ (fullSubcategory C P₀ : SSet.{u})}
    (hle : IsQuasicategoryLeftAdjoint τle (fullSubcategory C Q₀).ι)
    (hge : IsQuasicategoryLeftAdjoint (fullSubcategory C P₀).ι τge)
    (hπ' : π' ≫ (fullSubcategory C (P ⊓ Q)).ι =
      (τle ≫ (fullSubcategory C Q₀).ι) ≫ τge ≫ (fullSubcategory C P₀).ι) : AreHomotopic π π' := by
  subst hP hQ
  exact hπ.areHomotopic_of_exchange hC (h.isTruncationPair_left hC) (h.isTruncationPair_right hC)
    (.inl h.2.2.2.1.2) hle hge hπ'

omit [C.Quasicategory] in
private theorem existsUnique_lift {B : C.Subcomplex} {F : C ⟶ C} (h : SSet.Subcomplex.range F ≤ B) :
    ∃! f : C ⟶ (B : SSet.{u}), f ≫ B.ι = F :=
  ⟨SSet.Subcomplex.lift F h, SSet.Subcomplex.lift_ι _ _, fun f hf ↦ by
    rw [← cancel_mono B.ι, hf, SSet.Subcomplex.lift_ι]⟩

/-- Higher Algebra, Definition 1.2.1.11. The heart of a t-structure is the intersection of `C≥0` and
`C≤0`. The functors `πₙ` from `C` to the heart exist, they do not depend on the choices up to
homotopy, and they vanish on the objects in degrees `> n` and in degrees `< n`. -/
theorem heart : HASpec.heart.{u} := by
  intro C _ P Q (hC : IsStable C) (h : IsTStructure P Q) below above heart Pi₀ Pi₀' Pi
  have hP : shift P 0 = P := shift_zero hC h.1
  have hQ : shift Q 0 = Q := shift_zero hC h.2.1
  have hheart : fullSubcategory C (shift P 0 ⊓ shift Q 0) = heart := by rw [hP, hQ]
  have hPQ : shift Q (0 - 1) ≤ shift Q 0 ∨ shift Q 0 ≤ shift Q (0 - 1) :=
    .inl (h.shift_right_mono hC (by norm_num))
  have h₀ (π) : Pi₀ π ↔ IsDoubleTruncation P Q π := (isDoubleTruncation_iff hP hQ).symm
  have hn (n π) : Pi n π ↔ IsHomotopyObjectFunctor P Q n π := by
    refine exists₃_congr fun s t π₀ ↦ and_congr ?_ (and_congr ?_ (and_congr (h₀ π₀) Iff.rfl))
    · exact isSuspensionSection_iff.symm
    · exact isLoopSection_iff.symm
  simp only [h₀, hn]
  refine ⟨?_, fun τle τge hle hge ↦ ⟨existsUnique_lift ?_, existsUnique_lift ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hheart]
    ext n x
    exact ⟨fun hx ↦ ⟨fun v ↦ (hx v).1, fun v ↦ (hx v).2⟩, fun hx v ↦ ⟨hx.1 v, hx.2 v⟩⟩
  · rw [← hheart]
    exact (h.isTruncationPair hC 0).range_rightAdjoint_comp_leftAdjoint_le hC hPQ hle
  · rw [← hheart]
    exact (h.isTruncationPair hC 0).range_leftAdjoint_comp_rightAdjoint_le hC
      (h.isTruncationPair_add_one hC 0) hPQ hge
  · obtain ⟨_, _, _, π₀, _, _, h, -⟩ := h.exists_isHomotopyObjectFunctor hC 0
    exact ⟨π₀, h⟩
  · rintro π π' hπ ⟨τle, τge, hle, hge, hπ'⟩
    exact areHomotopic_of_exchange hC h hP hQ hπ hle hge hπ'
  · intro π hπ
    obtain ⟨_, σ, τ, _, hσ, hτ, -⟩ := h.exists_isHomotopyObjectFunctor hC 0
    exact ⟨⟨σ, τ, π, hσ, hτ, hπ, rfl⟩, hπ.areHomotopic_ι_comp⟩
  · exact fun n ↦ ⟨h.exists_isHomotopyObjectFunctor hC n, fun _ _ hπ hπ' ↦ hπ.areHomotopic hC hπ',
      fun π hπ x ↦ ⟨fun m hm hx ↦ hπ.isZero_of_lt hC h hm ((mem_fullSubcategory_obj_zero _ _).1 hx),
        fun m hm hx ↦ hπ.isZero_of_gt hC h hm ((mem_fullSubcategory_obj_zero _ _).1 hx)⟩⟩

end HABook
