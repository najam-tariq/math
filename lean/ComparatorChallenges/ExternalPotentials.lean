/- Frozen reference for family 020. Keep separate from the candidate import graph. -/
import NT.MathematicalPhysics.ExternalPotentials.WeightedFormalLog
import NT.MathematicalPhysics.ExternalPotentials.PureGraphMoment

namespace KontsevichExternal

open KontsevichPotential PowerSeries
open scoped PowerSeries NNReal BigOperators

noncomputable section

/-- The explicit independent-variable degree-five Taylor jet of the
pure-quintic normalized Gaussian partition function. -/
def pureExternalModel (u : ℂ) : MvPowerSeries ℕ ℂ := fun d =>
  if d=0 then 1
  else if d=Finsupp.single 0 5 then 180*u^2/800
  else if d=Finsupp.single 0 2+Finsupp.single 1 1 then 1800*u^2/800
  else if d=Finsupp.single 2 1 then 825*u^2/800
  else 0

private theorem pureExternalModel_slice (u : ℂ) (i j : ℕ) :
    coefficient i j (independentTimeSlice (pureExternalModel u)) =
      if i=0 ∧ j=0 then 1 else if i=5 ∧ j=0 then 180*u^2/800
        else if i=2 ∧ j=1 then 1800*u^2/800 else 0 := by
  rw [coefficient_independentTimeSlice,MvPowerSeries.coeff_apply]
  unfold pureExternalModel
  have he (a b : ℕ) :
      (Finsupp.single (0:ℕ) i+Finsupp.single 1 j : ℕ →₀ ℕ) =
        Finsupp.single 0 a+Finsupp.single 1 b ↔ i=a ∧ j=b := by
    constructor
    · intro h
      constructor
      · simpa using congrFun (congrArg DFunLike.coe h) 0
      · simpa using congrFun (congrArg DFunLike.coe h) 1
    · rintro ⟨rfl,rfl⟩
      rfl
  have hl : (Finsupp.single (0:ℕ) i+Finsupp.single 1 j : ℕ →₀ ℕ) ≠ Finsupp.single 2 1 := by
    intro h
    simpa using congrFun (congrArg DFunLike.coe h) 2
  rw [show (0:ℕ →₀ ℕ)=Finsupp.single 0 0+Finsupp.single 1 0 by simp,
    show (Finsupp.single (0:ℕ) 5 : ℕ →₀ ℕ)=Finsupp.single 0 5+Finsupp.single 1 0 by simp]
  simp only [he,if_neg hl]

private theorem pureExternalModel_t5 (u : ℂ) :
    MvPowerSeries.coeff (Finsupp.single 2 1) (pureExternalModel u)=825*u^2/800 := by
  rw [MvPowerSeries.coeff_apply]
  unfold pureExternalModel
  have hm (i j : ℕ) :
      Finsupp.single (2:ℕ) 1 ≠ (Finsupp.single 0 i+Finsupp.single 1 j : ℕ →₀ ℕ) := by
    intro h
    simpa using congrFun (congrArg DFunLike.coe h) 2
  rw [show (0:ℕ→₀ℕ)=Finsupp.single 0 0+Finsupp.single 1 0 by simp,if_neg (hm 0 0),
    show (Finsupp.single (0:ℕ) 5 : ℕ→₀ℕ)=Finsupp.single 0 5+Finsupp.single 1 0 by simp,
    if_neg (hm 5 0),if_neg (hm 2 1),if_pos rfl]

/-- The explicit jet has exactly the source's diagonal Gaussian pullback
through weight five, for every complex coefficient and every positive
diagonal precision in every dimension. -/
theorem pureExternalModel_agrees (u : ℂ) : PureTauAgreement u (pureExternalModel u) := by
  intro n lam hl k hk
  interval_cases k <;>
    norm_num [pureTimeJetAt,pureTimeJet,twoTimeRay,Finset.sum_range_succ,
      pureExternalModel_slice,pureExternalModel_t5,pureWeightTau,quinticPotentialAt,
      Complex.I_sq,div_pow,-coefficient_independentTimeSlice]
  rw [pure_quintic_gaussian_moment lam hl]
  ring

private theorem pureExternalModel_vanishes (u : ℂ) : VanishesBelow (pureExternalModel u-1) 5 := by
  intro d hd
  rw [map_sub,MvPowerSeries.coeff_one,MvPowerSeries.coeff_apply]
  unfold pureExternalModel
  have h5 : d ≠ Finsupp.single 0 5 := by
    intro he
    rw [he,← add_zero (Finsupp.single (0:ℕ) 5),
      ← Finsupp.single_zero (a:=1),oddExternalWeight_twoTime] at hd
    omega
  have h21 : d ≠ Finsupp.single 0 2+Finsupp.single 1 1 := by
    intro he
    rw [he,oddExternalWeight_twoTime] at hd
    omega
  have ht5 : d ≠ Finsupp.single 2 1 := by
    intro he
    have hh : oddExternalWeight (Finsupp.single 2 1)=5 := by
      norm_num [oddExternalWeight,Finsupp.support_single_ne_zero]
    rw [he,hh] at hd
    omega
  by_cases h : d=0 <;> simp [h,h5,h21,ht5]

/-- The formal logarithm has the same weight-five term as the tau series:
the constant tau coefficient is one and all intermediate weights vanish. -/
def pureLeadingFreeEnergy (u : ℂ) : Series :=
  independentTimeSlice (oddFormalLog (pureExternalModel u))

theorem pure_external_log_residual (u : ℂ) :
    coefficient 1 0 (logKdvResidual (pureLeadingFreeEnergy u))=9*u^2 := by
  rw [external_linear_residual]
  have hs (i j : ℕ) (hi : 0 < i) (hw : i+3*j≤5) :
      coefficient i j (pureLeadingFreeEnergy u)=coefficient i j (independentTimeSlice (pureExternalModel u)) := by
    have hd : (Finsupp.single (0:ℕ) i+Finsupp.single 1 j : ℕ →₀ ℕ)≠0 := by
      intro h
      exact hi.ne' (by simpa using congrFun (congrArg DFunLike.coe h) 0)
    simp only [pureLeadingFreeEnergy,coefficient_independentTimeSlice]
    rw [oddFormalLog_coeff_through_five (pureExternalModel_vanishes u) _
      (by simpa only [oddExternalWeight_twoTime] using hw), map_sub, MvPowerSeries.coeff_one,
      if_neg hd,sub_zero]
  rw [hs 5 0 (by decide) (by decide),hs 2 0 (by decide) (by decide),hs 3 0 (by decide) (by decide),
    hs 2 1 (by decide) (by decide)]
  norm_num [pureExternalModel_slice,-coefficient_independentTimeSlice]
  ring

/-- Purely quintic counterexample with the actual matrix integral and
the original independent external-time first KdV equation. -/
theorem kontsevich31_pure_quintic_refutation :
    PureTauAgreement 1 (pureExternalModel 1) ∧
    coefficient 1 0 (kdvResidual (independentTimeSlice (pureExternalModel 1)))=9 ∧
    coefficient 1 0 (logKdvResidual (pureLeadingFreeEnergy 1))=9 := by
  refine ⟨pureExternalModel_agrees 1,?_,?_⟩
  · simpa using pureJet_bilinear_residual (pureExternalModel_agrees 1)
  · simpa using pure_external_log_residual 1

#print axioms kontsevich31_pure_quintic_refutation

end
end KontsevichExternal
