import NT.QuantumInformation.BellInjection.ThermalSpectrum
import NT.QuantumInformation.BellInjection.PhysicalTermNorm
import NT.QuantumInformation.BellInjection.PhysicalObservableInterpolation
import NT.QuantumInformation.BellInjection.ReferenceIsometryTraceNorm

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma dualTraceNorm_real_diagonal (v : X→ℝ) :
    dualTraceNorm (Matrix.diagonal (fun i => (v i:ℂ))) = ∑ i,|v i| := by
  apply le_antisymm
  · apply (dualTraceNorm_le_iff _ _).mpr
    intro W hW
    change ‖∑ i,(W*Matrix.diagonal (fun i => (v i:ℂ))) i i‖≤_
    simp only [Matrix.mul_diagonal]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hc := euclideanSize_mulVec W (Pi.single i (1:ℂ))
    rw [Matrix.mulVec_single_one,euclideanSize_single_one,mul_one] at hc
    have hs : ‖W i i‖≤euclideanSize (W.col i) := by
      apply (sq_le_sq₀ (norm_nonneg _) (euclideanSize_nonneg _)).mp
      rw [euclideanSize_sq]
      exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖W j i‖)
        (Finset.mem_univ i)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs.trans (hc.trans hW)) (abs_nonneg _)
  · let w : X→ℂ := fun i => if 0≤v i then 1 else -1
    have hw : ‖Matrix.diagonal w‖≤1 := by
      rw [Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      unfold w
      split <;> simp
    have hv : Matrix.trace (Matrix.diagonal w*Matrix.diagonal (fun i => (v i:ℂ))) =
        ((∑ i,|v i|):ℝ) := by
      change (∑ i,(Matrix.diagonal w*Matrix.diagonal (fun i => (v i:ℂ))) i i) = _
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mul_diagonal,Matrix.diagonal_apply_eq,w]
      by_cases h : 0≤v i
      · simp [h,abs_of_nonneg h]
      · simp [h,abs_of_neg (lt_of_not_ge h)]
    have he := (dualTraceNorm_le_iff (Matrix.diagonal (fun i => (v i:ℂ))) _).mp le_rfl _ hw
    rw [hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (v i))] at he
    exact he

variable (d : ℕ) [NeZero d] {J : Type*} [Fintype J] (m : ℕ) [NeZero m]

/-- Gibbs density normalized by the actual matrix trace. -/
def physicalGibbsDensity (g β : ℝ) : Matrix (PhysicalBasis d J m) (PhysicalBasis d J m) ℂ :=
  let B := NormedSpace.exp ((-(β:ℂ)) • physicalHamiltonian d (J:=J) m g)
  (B.trace)⁻¹ • B

/-- The exact trace distance of the normalized full Gibbs matrix to
the full uniform state is the previously bounded spectral mean. -/
theorem physicalGibbsDistance_eq (g β : ℝ) :
    dualTraceNorm (physicalGibbsDensity d (J:=J) m g β -
      (Fintype.card (PhysicalBasis d J m):ℂ)⁻¹ • 1) =
      gibbsDiagonalDistance d (J:=J) m g β := by
  let U := Matrix.blockDiagonal (fun _ : BathBasis J m => normalizedBellMatrix d)
  let E := PhysicalBasis d J m
  let f : E→ℝ := fun i => Real.exp (-β*spectralEnergy d m g i)
  let Z := ∑ i,f i
  let D := (Fintype.card E:ℝ)
  have hu : Uᴴ*U=1 := by
    unfold U
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    simp only [normalizedBellMatrix_column_gram]
    exact Matrix.blockDiagonal_one
  have hv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have hf : NormedSpace.exp ((-(β:ℂ)) • physicalHamiltonian d (J:=J) m g) =
      U*Matrix.diagonal (fun i => (f i:ℂ))*Uᴴ := by
    rw [physical_boltzmann_spectrum]
    simp_rw [bellSpectral_normalized,← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp]
    unfold U
    have hDg : Matrix.diagonal (fun i => (f i:ℂ)) = Matrix.blockDiagonal
        (fun σ : BathBasis J m => Matrix.diagonal (fun a : Hubs d => (f (a,σ):ℂ))) := by
      rw [Matrix.blockDiagonal_diagonal]
    rw [hDg,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
  have ht : Matrix.trace (U*Matrix.diagonal (fun i => (f i:ℂ))*Uᴴ)=(Z:ℂ) := by
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,Matrix.trace_diagonal,Complex.ofReal_sum]
  have hs :
      physicalGibbsDensity d (J:=J) m g β - (Fintype.card E:ℂ)⁻¹ • 1 =
        U*Matrix.diagonal (fun i => ((f i/Z-1/D:ℝ):ℂ))*Uᴴ := by
    simp only [physicalGibbsDensity,hf,ht]
    push_cast
    have hI : (Fintype.card E:ℂ)⁻¹ • (1:Matrix E E ℂ) =
        U*((Fintype.card E:ℂ)⁻¹ • 1)*Uᴴ := by
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hv]
    have hdiag : (Z:ℂ)⁻¹ • Matrix.diagonal (fun i : E => (f i:ℂ)) -
        (Fintype.card E:ℂ)⁻¹ • 1 =
        Matrix.diagonal (fun i : E => (f i:ℂ)/(Z:ℂ)-1/(D:ℂ)) := by
      ext i j
      by_cases h : i=j <;>
        simp [h,Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,D,div_eq_mul_inv] <;> ring
    rw [hI,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.sub_mul,← Matrix.mul_sub,hdiag]
  change dualTraceNorm (physicalGibbsDensity d (J:=J) m g β-(Fintype.card E:ℂ)⁻¹ • 1)=_
  rw [hs,dualTraceNorm_isometric_sandwich U hu,dualTraceNorm_real_diagonal]
  unfold gibbsDiagonalDistance gibbsRelativeWeight energyMoment uniformMean
  change (∑ i : E,|f i/Z-1/D|) = (∑ i : E,|f i/(Z/D)-1|)/D
  haveI : Nonempty E := energyLabel_nonempty d (J:=J) m
  have hD : 0<D := Nat.cast_pos.mpr Fintype.card_pos
  have hZ : 0<Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = |(f i/(Z/D)-1)/D| := by congr 1; field_simp
    _ = _ := by rw [abs_div,abs_of_nonneg hD.le]

#print axioms dualTraceNorm_real_diagonal
#print axioms physicalGibbsDistance_eq

end
end FastScramblers
