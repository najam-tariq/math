import NT.MathematicalPhysics.ExternalPotentials.MixedExternal

namespace KontsevichExternal

open KontsevichPotential PowerSeries
open scoped BigOperators PowerSeries NNReal

noncomputable section

/-- The three independent-time Taylor coefficients of log Z needed
in the first KdV equation at the origin, for Z(0)=1. -/
def logTimeJet (Z : Series) : Series :=
  PowerSeries.mk fun i => PowerSeries.mk fun j =>
    if i=2 ∧ j=0 then coefficient 2 0 Z-(coefficient 1 0 Z)^2/2
    else if i=4 ∧ j=0 then
      coefficient 4 0 Z-coefficient 1 0 Z*coefficient 3 0 Z-(coefficient 2 0 Z)^2/2
        +(coefficient 1 0 Z)^2*coefficient 2 0 Z-(coefficient 1 0 Z)^4/4
    else if i=1 ∧ j=1 then coefficient 1 1 Z-coefficient 1 0 Z*coefficient 0 1 Z
    else 0

private theorem ray_coeff_zero (Z : Series) (x y : ℂ) :
    coeff 0 (twoTimeRay x y Z)=coefficient 0 0 Z := by
  simp [twoTimeRay]

private theorem ray_coeff_one (Z : Series) (x y : ℂ) :
    coeff 1 (twoTimeRay x y Z)=coefficient 1 0 Z*x := by
  simp [twoTimeRay]

private theorem ray_coeff_three (Z : Series) (x y : ℂ) :
    coeff 3 (twoTimeRay x y Z)=coefficient 3 0 Z*x^3+coefficient 0 1 Z*y := by
  norm_num [twoTimeRay,Finset.sum_range_succ]

theorem logTimeJet_ray (Z : Series) (hZ : coefficient 0 0 Z=1)
    (x y : ℂ) {k : ℕ} (hk : k=2 ∨ k=4) :
    coeff k (twoTimeRay x y (logTimeJet Z))=coeff k (formalLog (twoTimeRay x y Z)) := by
  have h0 : coeff 0 (twoTimeRay x y Z)=1 := (ray_coeff_zero Z x y).trans hZ
  rcases hk with rfl | rfl
  · rw [twoTimeRay_weight_two,formalLog_coeff_two _ h0,twoTimeRay_weight_two,ray_coeff_one]
    simp [coefficient,logTimeJet]
    ring
  · rw [twoTimeRay_weight_four,formalLog_coeff_four _ h0,ray_coeff_one,ray_coeff_three,
      twoTimeRay_weight_two,twoTimeRay_weight_four]
    simp [coefficient,logTimeJet]
    ring

private theorem coefficient_congr_log {X Y : PowerSeries ℂ} (hx : coeff 0 X=1)
    (h : ∀ k≤4, coeff k X=coeff k Y) {k : ℕ} (hk : k=2 ∨ k=4) :
    coeff k (formalLog X)=coeff k (formalLog Y) := by
  have hy : coeff 0 Y=1 := (h 0 (by decide)).symm.trans hx
  rcases hk with rfl | rfl
  · rw [formalLog_coeff_two _ hx,formalLog_coeff_two _ hy,h 2 (by decide),h 1 (by decide)]
  · rw [formalLog_coeff_four _ hx,formalLog_coeff_four _ hy,
      h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]

/-- The bilinear tau equation at the origin agrees with the log equation
there after normalization, with the exact Hirota factors. -/
theorem kdv_residual_origin_eq_logTimeJet (Z : Series) (hZ : coefficient 0 0 Z=1) :
    coefficient 0 0 (kdvResidual Z)=coefficient 0 0 (logKdvResidual (logTimeJet Z)) := by
  rw [external_constant_residual]
  simp only [kdvResidual,coefficient_add_zero,coefficient_sub_zero,
    coefficient_scalar_mul_zero,coefficient_mul_zero,coefficient_dx_zero,coefficient_dy_zero,
    hZ]
  norm_num
  simp only [coefficient,logTimeJet,PowerSeries.coeff_mk]
  norm_num
  ring

/-- Gaussian agreement through external weight four for the normalized
tau series itself, before taking any logarithm. -/
def MixedAiryTauJet (a u : ℂ) (Z : Series) : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ≥0), (∀ i, 0 < lam i) → ∀ k : ℕ, k≤4 →
    coeff k (airyTimeRay lam Z)=coeff k (mixedWeightTau lam a u)

theorem mixedAiryTauJet_constant {a u : ℂ} {Z : Series} (h : MixedAiryTauJet a u Z) :
    coefficient 0 0 Z=1 := by
  have h0 := h 1 (fun _ => 1) (fun _ => by norm_num) 0 (by decide)
  rwa [airyTimeRay,ray_coeff_zero,mixedWeightTau_zero] at h0

theorem mixedAiryTauJet_to_log {a u : ℂ} {Z : Series} (h : MixedAiryTauJet a u Z) :
    MixedAiryJet a u (logTimeJet Z) := by
  intro n lam hl k hk
  have hz := mixedAiryTauJet_constant h
  rw [airyTimeRay,logTimeJet_ray _ hz _ _ hk]
  apply coefficient_congr_log _ (h n lam hl) hk
  simpa only [airyTimeRay,ray_coeff_zero] using hz

theorem mixed_airy_bilinear_residual {a u : ℂ} {Z : Series} (h : MixedAiryTauJet a u Z) :
    coefficient 0 0 (kdvResidual Z) = -6*a^3*u := by
  rw [kdv_residual_origin_eq_logTimeJet _ (mixedAiryTauJet_constant h)]
  exact mixed_airy_residual (mixedAiryTauJet_to_log h)

theorem external_mixed_tau_kdv_impossible :
    ¬ ∀ a u : ℂ, ∃ Z : Series, MixedAiryTauJet a u Z ∧ kdvResidual Z=0 := by
  rintro h
  obtain ⟨Z,hZ,h0⟩ := h 1 1
  have h6 := mixed_airy_bilinear_residual hZ
  simp [h0,coefficient] at h6

#print axioms mixed_airy_bilinear_residual
#print axioms external_mixed_tau_kdv_impossible

end
end KontsevichExternal
