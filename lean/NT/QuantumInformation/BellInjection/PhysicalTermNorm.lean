import NT.QuantumInformation.BellInjection.PhysicalTimeInterpolation

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d] {J : Type*} [Fintype J]

/-- The norm of each supported three-site term is strictly less
than the positive collective coefficient. -/
theorem spectatorTerm_opNorm_lt (m : ℕ) {g : ℝ} (hg : 0<g) (j : J) :
    ‖spectatorTerm d m g j‖<g := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image (Finset.univ : Finset (BellLabel d))
    (fun u => |bellEnergy d u|) Finset.univ_nonempty
  let b := |bellEnergy d u|
  have hb : 0≤b := abs_nonneg _
  have hb₁ : b<1 := bellEnergy_abs_lt_one d u
  have hB : ‖bellHamiltonian d‖≤b := by
    unfold bellHamiltonian
    exact bellSpectral_opNorm_le d hb fun v => (Complex.norm_real _).trans_le
      (by simpa only [Real.norm_eq_abs] using hu v (Finset.mem_univ _))
  have he : spectatorTerm d m g j = Matrix.blockDiagonal
      (fun σ : BathBasis J m => ((g:ℂ)*(bathSign (σ j):ℂ)) • bellHamiltonian d) := by
    ext x y
    rw [spectatorTerm,Matrix.blockDiagonal_apply]
    rfl
  rw [he]
  apply lt_of_le_of_lt (opNorm_blockDiagonal_le _ (mul_nonneg hg.le hb) ?_)
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hb₁ hg
  · intro σ
    have hs : |bathSign (σ j)|=1 := by unfold bathSign; split <;> norm_num
    rw [norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hg,hs,mul_one]
    exact mul_le_mul_of_nonneg_left hB hg.le

#print axioms spectatorTerm_opNorm_lt

end
end FastScramblers
