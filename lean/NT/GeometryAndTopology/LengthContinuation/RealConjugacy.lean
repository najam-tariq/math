import NT.GeometryAndTopology.LengthContinuation.RealBase
import NT.GeometryAndTopology.LengthContinuation.ExactPath

namespace FGLength

open Matrix Complex
open scoped MatrixGroups UpperHalfPlane

noncomputable section

def phi : ℝ := (1+d5)/2

theorem phi_sq : phi^2=phi+1 := by unfold phi; nlinarith [d5_sq]
theorem ev_eq_phi : ev=phi+1 := by unfold ev phi; ring
theorem inv_eq_phi : ev⁻¹=2-phi := by rw [ev_inv]; unfold phi; ring

def rawP : Matrix (Fin 2) (Fin 2) ℝ := !![phi,1;1,-phi]
def specialBReal : SLR := ⟨!![bb₀,bb₁;bb₁,bb₂], by rw [det_fin_two_of,bb_det_real]⟩

theorem realA_intertwining :
    realA.val * rawP = rawP * (diagReal ev (by linarith [ev_gt_one])).val := by
  have hi : (phi+1)⁻¹=2-phi := by rw [←ev_eq_phi,inv_eq_phi]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [realA,rawP,diagReal,Matrix.mul_apply,Fin.sum_univ_two,
      ev_eq_phi,hi] <;> nlinarith [phi_sq]

theorem realB_intertwining : realB.val * rawP=rawP * specialBReal.val := by
  have hd3 : d5^3=5*d5 := by rw [pow_succ,d5_sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [realB,rawP,specialBReal,Matrix.mul_apply,Fin.sum_univ_two,
      phi,bb₀,bb₁,bb₂] <;> field_simp [d5_pos.ne'] <;>
    nlinarith [d5_sq,hd3]

def complexify : SLR →* SLC := Matrix.SpecialLinearGroup.map Complex.ofRealHom

theorem complexify_diag : complexify (diagReal ev (by linarith [ev_gt_one]))=explicitA := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [complexify,diagReal,explicitA,diag,Complex.ofReal_inv]

theorem complexify_specialB : complexify specialBReal=explicitB := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [complexify,specialBReal,explicitB,initialB]

def rawPC : M2 := Complex.ofRealHom.mapMatrix rawP
def pg : ℝ := phi^2+1
def normFactor : ℂ := Complex.I * ((Real.sqrt pg:ℝ):ℂ)⁻¹

theorem normalize_det : det (normFactor • rawPC)=1 := by
  have hpos : 0<pg := by unfold pg; positivity
  have hpc : (pg:ℂ)≠0 := by exact_mod_cast hpos.ne'
  have hdet : det rawPC=-(pg:ℂ) := by
    unfold rawPC
    rw [←Complex.ofRealHom.map_det]
    simp [pg,rawP,det_fin_two_of,pow_two]
    ring
  have ht : (((Real.sqrt pg:ℝ):ℂ))^2=(pg:ℂ) := by
    exact_mod_cast Real.sq_sqrt hpos.le
  rw [det_smul,Fintype.card_fin,normFactor,mul_pow,Complex.I_sq,inv_pow,ht,hdet]
  field_simp

def conjugator : SLC := ⟨normFactor • rawPC,normalize_det⟩

theorem conj_realA : complexify realA * conjugator=conjugator * explicitA := by
  have h := congrArg Complex.ofRealHom.mapMatrix realA_intertwining
  rw [map_mul,map_mul] at h
  apply Subtype.ext
  change (complexify realA).val * (normFactor • rawPC) = (normFactor • rawPC) * explicitA.val
  rw [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  have he := congrArg Subtype.val complexify_diag
  exact h.trans (congrArg (rawPC * ·) he)

theorem conj_realB : complexify realB * conjugator=conjugator * explicitB := by
  have h := congrArg Complex.ofRealHom.mapMatrix realB_intertwining
  rw [map_mul,map_mul] at h
  apply Subtype.ext
  change (complexify realB).val * (normFactor • rawPC) = (normFactor • rawPC) * explicitB.val
  rw [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  have he := congrArg Subtype.val complexify_specialB
  exact h.trans (congrArg (rawPC * ·) he)

end
end FGLength
