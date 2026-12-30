import NT.QuantumInformation.BellInjection.GibbsWeights

open Matrix
open scoped BigOperators Classical Matrix Matrix.Norms.Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {J : Type*} [Fintype J]

theorem bellSpectral_exp (w : BellLabel d→ℂ) :
    NormedSpace.exp (bellSpectral d w)=bellSpectral d (fun u => Complex.exp (w u)) := by
  rw [bellSpectral_eq_diagonal,Matrix.exp_units_conj,Matrix.exp_diagonal,bellSpectral_eq_diagonal]
  congr 3
  funext u
  have h := NormedSpace.map_exp (Pi.evalAlgHom ℂ (fun _ : BellLabel d => ℂ) u) (continuous_apply u) w
  exact h.trans (congrFun Complex.exp_eq_exp_ℂ (w u)).symm

theorem bellSpectral_rescale (w : BellLabel d→ℂ) (c : ℂ) :
    c • bellSpectral d w=bellSpectral d (fun u => c*w u) := by
  unfold bellSpectral
  rw [Finset.smul_sum]
  simp only [smul_smul]

/-- The exact Boltzmann exponential of the physical three-site sum
has the weights exp(-β E) at the spectral labels used in the thermal
estimate. This concerns the Gibbs comparator, not the pure reservoir. -/
theorem physical_boltzmann_spectrum (m : ℕ) (g β : ℝ) :
    NormedSpace.exp ((-(β:ℂ)) • physicalHamiltonian d (J := J) m g) =
      Matrix.blockDiagonal (fun σ : BathBasis J m =>
        bellSpectral d (fun u => Complex.exp (-(β:ℂ)*(spectralEnergy d m g (u,σ):ℂ)))) := by
  rw [physicalHamiltonian_blocks,←Matrix.blockDiagonal_smul,Matrix.exp_blockDiagonal]
  congr 1
  funext σ
  let f : BathBasis J m → Matrix (Hubs d) (Hubs d) ℂ :=
    (-(β:ℂ)) • (fun ξ => ((g*bathField ξ:ℝ):ℂ) • bellHamiltonian d)
  have h := NormedSpace.map_exp (Pi.evalAlgHom ℂ (fun _ : BathBasis J m =>
    Matrix (Hubs d) (Hubs d) ℂ) σ) (continuous_apply σ) f
  change NormedSpace.exp f σ=_
  refine h.trans ?_
  change NormedSpace.exp ((-(β:ℂ)) • (((g*bathField σ:ℝ):ℂ) • bellHamiltonian d))=_
  unfold bellHamiltonian
  rw [bellSpectral_rescale,bellSpectral_rescale,bellSpectral_exp]
  congr 1
  funext u
  congr 1
  unfold spectralEnergy
  push_cast
  ring

#print axioms physical_boltzmann_spectrum

end
end FastScramblers
