import NT.QuantumInformation.BellInjection.BellEvolution
import NT.QuantumInformation.BellInjection.BathPhases

open Finset Matrix
open scoped BigOperators Classical Matrix Matrix.Norms.Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {J : Type*} [Fintype J]

abbrev BathBasis (J : Type*) (m : ℕ) := J→BathSite m
abbrev PhysicalBasis (d : ℕ) (J : Type*) (m : ℕ) := Hubs d × BathBasis J m

/-- The exact j-th interaction has the Bell Hamiltonian on A,C and
one diagonal sign on spectator j. -/
def spectatorTerm (m : ℕ) (g : ℝ) (j : J) :
    Matrix (PhysicalBasis d J m) (PhysicalBasis d J m) ℂ :=
  fun x y => if x.2=y.2 then (g:ℂ)*(bathSign (x.2 j):ℂ)*bellHamiltonian d x.1 y.1 else 0

def physicalHamiltonian (m : ℕ) (g : ℝ) :
    Matrix (PhysicalBasis d J m) (PhysicalBasis d J m) ℂ :=
  ∑ j : J, spectatorTerm d m g j

lemma spectatorTerm_support (m : ℕ) (g : ℝ) (j : J) (x y : PhysicalBasis d J m) :
    spectatorTerm d m g j x y =
      (∏ k ∈ (Finset.univ : Finset J).erase j, if x.2 k=y.2 k then (1:ℂ) else 0)*
      (if x.2 j=y.2 j then (g:ℂ)*(bathSign (x.2 j):ℂ)*bellHamiltonian d x.1 y.1 else 0) := by
  unfold spectatorTerm
  by_cases h : x.2=y.2
  · simp [h]
  · rw [if_neg h]
    by_cases hj : x.2 j=y.2 j
    · obtain ⟨k,hk⟩ : ∃ k,x.2 k≠y.2 k := by
        by_contra! hh
        exact h (funext hh)
      have hkj : k≠j := fun he => hk (he.symm ▸ hj)
      have hz : (∏ k ∈ (Finset.univ : Finset J).erase j,
          if x.2 k=y.2 k then (1:ℂ) else 0)=0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj,Finset.mem_univ _⟩) (if_neg hk)
      rw [hz,zero_mul]
    · rw [if_neg hj,mul_zero]

theorem physicalHamiltonian_blocks (m : ℕ) (g : ℝ) :
    physicalHamiltonian d (J := J) m g =
      Matrix.blockDiagonal (fun σ : BathBasis J m => ((g*bathField σ:ℝ):ℂ) • bellHamiltonian d) := by
  ext x y
  unfold physicalHamiltonian
  rw [Matrix.sum_apply,Matrix.blockDiagonal_apply]
  by_cases h : x.2=y.2
  · simp only [spectatorTerm,if_pos h,Matrix.smul_apply,smul_eq_mul,bathField,Complex.ofReal_mul,
      Complex.ofReal_sum,←Finset.mul_sum,←Finset.sum_mul]
  · simp [spectatorTerm,h]

theorem spectatorTerm_hermitian (m : ℕ) (g : ℝ) (j : J) :
    (spectatorTerm d m g j)ᴴ=spectatorTerm d m g j := by
  ext x y
  have hm := congrArg (fun M : Matrix (Hubs d) (Hubs d) ℂ => M x.1 y.1) (bellHamiltonian_hermitian d)
  change star (bellHamiltonian d y.1 x.1)=bellHamiltonian d x.1 y.1 at hm
  by_cases h : x.2=y.2
  · simp [Matrix.conjTranspose_apply,spectatorTerm,h,hm,mul_comm,mul_left_comm]
  · simp [Matrix.conjTranspose_apply,spectatorTerm,h,Ne.symm h]

theorem physicalHamiltonian_hermitian (m : ℕ) (g : ℝ) :
    (physicalHamiltonian d (J := J) m g)ᴴ=physicalHamiltonian d m g := by
  unfold physicalHamiltonian
  rw [Matrix.conjTranspose_sum]
  simp only [spectatorTerm_hermitian]

/-- The exact Schrödinger propagator splits over bath basis states. -/
theorem physical_evolution_blocks (m : ℕ) (g t : ℝ) :
    NormedSpace.exp (evolutionScalar t • physicalHamiltonian d (J := J) m g) =
      Matrix.blockDiagonal (fun σ : BathBasis J m => bellEvolution d (g*t*bathField σ)) := by
  rw [physicalHamiltonian_blocks,← Matrix.blockDiagonal_smul,Matrix.exp_blockDiagonal]
  congr 1
  funext σ
  rw [bellEvolution_eq_exp]
  let f : BathBasis J m → Matrix (Hubs d) (Hubs d) ℂ :=
    evolutionScalar t • (fun σ => ((g*bathField σ:ℝ):ℂ) • bellHamiltonian d)
  have he := NormedSpace.map_exp (Pi.evalAlgHom ℂ (fun _ : BathBasis J m =>
      Matrix (Hubs d) (Hubs d) ℂ) σ) (continuous_apply σ) f
  change NormedSpace.exp f σ=_
  refine he.trans (congrArg NormedSpace.exp ?_)
  change evolutionScalar t • (((g*bathField σ:ℝ):ℂ) • bellHamiltonian d) =
    evolutionScalar (g*t*bathField σ) • bellHamiltonian d
  rw [smul_smul]
  congr 1
  unfold evolutionScalar
  push_cast
  ring

#print axioms spectatorTerm_support
#print axioms physicalHamiltonian_blocks
#print axioms physical_evolution_blocks

end
end FastScramblers
