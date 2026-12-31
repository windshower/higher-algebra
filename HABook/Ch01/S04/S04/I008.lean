module

public import HASpec.Ch01.S04.S04.I008
import HigherAlgebra.Spectra.Evaluation.ZeroSpherePushout
import HigherAlgebra.Spectra.FullyFaithful

public section

open HigherAlgebra.Spectra

universe u

/-- Higher Algebra, Lemma 1.4.4.8 (p. 158). An exact functor `G : C ⟶ Sp(D)` from
a stable quasicategory `C` into spectrum objects of a quasicategory `D` admitting
finite limits is fully faithful whenever `Ω∞ ∘ G : C ⟶ D` is fully faithful. -/
theorem HABook.fullyFaithfulToSpectrumObjects : HASpec.fullyFaithfulToSpectrumObjects.{u} := by
  intro C D _ _ hC hD s0 hs0 _ G hG hg
  obtain ⟨σ, h00, h10, h01, hpo, hr⟩ := hs0
  exact fullyFaithful_of_comp_omegaInfinity hC hD s0
    (isZeroSphere_of_isPushoutSquare σ h00 h10 h01 hpo hr) G hG hg
