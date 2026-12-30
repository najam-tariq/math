import NT.QuantumInformation.BellInjection.PhysicalHamiltonian

open Finset Matrix
open scoped BigOperators Classical Matrix
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]

def hiddenAveragedEvolution (J : Type*) [Fintype J] (m : ℕ) (g t visible : ℝ)
    (M : Matrix (Hubs d) (Hubs d) ℂ) : Matrix (Hubs d) (Hubs d) ℂ :=
  ∑ σ : BathBasis J m, (((2*m:ℕ):ℂ)^Fintype.card J)⁻¹ •
    (bellEvolution d (g*t*(visible+bathField σ))*M*(bellEvolution d (g*t*(visible+bathField σ)))ᴴ)

def differentialPhase (g t : ℝ) (u v : BellLabel d) : ℝ :=
  -(g*t*(bellEnergy d u-bellEnergy d v))

def mixedBlockFactor (J : Type*) [Fintype J] (m : ℕ) (g t visible : ℝ) (u v : BellLabel d) : ℂ :=
  Complex.exp (((differentialPhase d g t u v*visible:ℝ):ℂ)*Complex.I)*
    bathPhaseAverage J m (differentialPhase d g t u v)

lemma averaged_differentialPhase {J : Type*} [Fintype J] (m : ℕ) (g t visible : ℝ)
    (u v : BellLabel d) :
    (∑ σ : BathBasis J m,
      Complex.exp (evolutionScalar (g*t*(visible+bathField σ))*((bellEnergy d u-bellEnergy d v:ℝ):ℂ)) /
        ((2*m:ℕ):ℂ)^Fintype.card J) = mixedBlockFactor d J m g t visible u v := by
  unfold mixedBlockFactor bathPhaseAverage bathExponentialAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← mul_div_assoc,← Complex.exp_add]
  congr 2
  unfold differentialPhase evolutionScalar
  push_cast
  ring

/-- Tracing the hidden maximally mixed spectator sites in a fixed
observed bath block multiplies exactly the u,v Bell block by the
relative phase times the hidden cosine moment. The input block M
need not be positive; off-diagonal reference blocks are allowed. -/
theorem mixed_bath_exact_blocks {J : Type*} [Fintype J] (m : ℕ) (g t visible : ℝ)
    (M : Matrix (Hubs d) (Hubs d) ℂ) :
    hiddenAveragedEvolution d J m g t visible M =
      ∑ u : BellLabel d, ∑ v : BellLabel d, mixedBlockFactor d J m g t visible u v •
        (bellProjector d u*M*bellProjector d v) := by
  unfold hiddenAveragedEvolution
  simp_rw [bellEvolution_blocks, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [smul_smul]
  rw [← Finset.sum_smul,← averaged_differentialPhase]
  apply congrArg (fun z : ℂ => z • (bellProjector d u*M*bellProjector d v))
  apply Finset.sum_congr rfl
  intro σ _
  rw [div_eq_mul_inv,mul_comm]

lemma mixedBlockFactor_diagonal {J : Type*} [Fintype J] (m : ℕ) [NeZero m] (g t visible : ℝ)
    (u : BellLabel d) : mixedBlockFactor d J m g t visible u u=1 := by
  unfold mixedBlockFactor differentialPhase
  simp [bath_phase_factor]

/-- The explicit spectral gap and bounded phase step yield the
uniform dephasing bound on each off-diagonal Bell block factor. -/
theorem mixedBlockFactor_offdiag_bound {J : Type*} [Fintype J] (m : ℕ) [NeZero m]
    {g T t : ℝ} (visible : ℝ) (hg : 0≤g) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hstep : 4*g*T≤1) (u v : BellLabel d) (huv : u≠v) :
    ‖mixedBlockFactor d J m g t visible u v‖≤
      Real.exp (-(Fintype.card J:ℝ)*(g*T)^2/(2*(d:ℝ)^4)) := by
  let θ := differentialPhase d g t u v
  let gap := bellEnergy d u-bellEnergy d v
  let D := (d:ℝ)
  have hD : 0<D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have ht : 0≤t := hT.trans ht₀
  have hglo : 2/D^2≤|gap| := bellEnergy_gap d u v huv
  have hghi : |gap|≤2 := (abs_sub _ _).trans
    (show |bellEnergy d u|+|bellEnergy d v|≤2 by linarith [bellEnergy_abs_lt_one d u,bellEnergy_abs_lt_one d v])
  have he : |θ|=g*t*|gap| := by
    unfold θ differentialPhase gap
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hg,abs_of_nonneg ht]
  have hstep' : |θ|≤1 := by
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_left ht₁ hg
    have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg gap)
    have h₃ := mul_le_mul_of_nonneg_left hghi (mul_nonneg hg (mul_nonneg (by norm_num : (0:ℝ)≤2) hT))
    nlinarith only [h₂,h₃,hstep]
  have hlow : (g*T)*(2/D^2)≤|θ| := by
    rw [he]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht₀ hg) hglo (by positivity) (mul_nonneg hg ht)
  have hsq : ((g*T)*(2/D^2))^2≤θ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (show 0 ≤ g*T*(2/D^2) by positivity) hlow 2
  have hphase : ‖Complex.exp (((θ*visible:ℝ):ℂ)*Complex.I)‖=1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  unfold mixedBlockFactor
  rw [norm_mul]
  change ‖Complex.exp (((θ*visible:ℝ):ℂ)*Complex.I)‖*‖bathPhaseAverage J m θ‖≤_
  rw [hphase,one_mul]
  refine (bath_phase_norm_le m hstep').trans (Real.exp_le_exp.mpr ?_)
  have hC : 0≤(Fintype.card J:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ -(Fintype.card J:ℝ)*(((g*T)*(2/D^2))^2)/8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hC)) (by norm_num)
    _ = _ := by change _=-(Fintype.card J:ℝ)*(g*T)^2/(2*D^4); field_simp [hD.ne']; ring

#print axioms mixed_bath_exact_blocks
#print axioms mixedBlockFactor_offdiag_bound

end
end FastScramblers
