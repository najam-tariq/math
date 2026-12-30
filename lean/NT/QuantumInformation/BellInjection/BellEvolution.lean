import NT.QuantumInformation.BellInjection.BellPinching
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.Exponential

open Finset Matrix
open scoped BigOperators Classical Matrix ComplexConjugate
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]

lemma bellLabel_card : Fintype.card (BellLabel d)=d*d := by
  simp [BellLabel,Site,Fintype.card_prod,ZMod.card]

def bellRank (u : BellLabel d) : ℕ := (Fintype.equivFin (BellLabel d) u).val

lemma bellRank_lt (u : BellLabel d) : bellRank d u < d*d := by
  rw [← bellLabel_card d]
  exact (Fintype.equivFin (BellLabel d) u).isLt

lemma bellRank_injective : Function.Injective (bellRank d) := fun _ _ h =>
  (Fintype.equivFin (BellLabel d)).injective (Fin.ext h)

/-- Equally spaced, nondegenerate energies in (-1,1). The rank is
one enumeration of all d² distinct generalized Bell labels. -/
def bellEnergy (u : BellLabel d) : ℝ :=
  (2*(bellRank d u:ℝ)-(d:ℝ)^2+1)/(d:ℝ)^2

lemma bellEnergy_abs_lt_one (u : BellLabel d) : |bellEnergy d u|<1 := by
  have hd : 0<(d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hU : (bellRank d u:ℝ)+1≤(d:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast (bellRank_lt d u)
  unfold bellEnergy
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ (sq_pos_of_pos hd)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) (bellRank d u)]
  · apply (div_lt_iff₀ (sq_pos_of_pos hd)).mpr
    linarith

/-- Any two distinct Bell energies differ by at least 2/d². -/
theorem bellEnergy_gap (u v : BellLabel d) (huv : u≠v) :
    2/(d:ℝ)^2 ≤ |bellEnergy d u-bellEnergy d v| := by
  have hd : 0<(d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h : bellRank d u≠bellRank d v := fun h => huv (bellRank_injective d h)
  unfold bellEnergy
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hd)).mpr
  rcases lt_or_gt_of_ne h with hlt|hlt
  · have hr : (bellRank d u:ℝ)+1≤(bellRank d v:ℝ) := by exact_mod_cast hlt
    exact (show (2:ℝ)≤ -(2*(bellRank d u:ℝ)-(d:ℝ)^2+1-(2*(bellRank d v:ℝ)-(d:ℝ)^2+1)) by linarith).trans (neg_le_abs _)
  · have hr : (bellRank d v:ℝ)+1≤(bellRank d u:ℝ) := by exact_mod_cast hlt
    exact (show (2:ℝ)≤2*(bellRank d u:ℝ)-(d:ℝ)^2+1-(2*(bellRank d v:ℝ)-(d:ℝ)^2+1) by linarith).trans (le_abs_self _)

def bellSpectral (w : BellLabel d→ℂ) : Matrix (Hubs d) (Hubs d) ℂ :=
  ∑ u, w u • bellProjector d u

def bellBasisUnit : (Matrix (Hubs d) (Hubs d) ℂ)ˣ where
  val := bellMatrix d
  inv := (d:ℂ)⁻¹ • (bellMatrix d)ᴴ
  val_inv := by
    rw [mul_smul_comm,bellMatrix_row_gram,inv_smul_smul₀ (dimension_ne_zero d)]
  inv_val := by
    rw [smul_mul_assoc,bellMatrix_column_gram,inv_smul_smul₀ (dimension_ne_zero d)]

theorem bellSpectral_eq_diagonal (w : BellLabel d→ℂ) :
    bellSpectral d w=
      (bellBasisUnit d : Matrix (Hubs d) (Hubs d) ℂ)*Matrix.diagonal w*
        (↑((bellBasisUnit d)⁻¹) : Matrix (Hubs d) (Hubs d) ℂ) := by
  ext i j
  change (bellSpectral d w) i j=((bellMatrix d)*Matrix.diagonal w*((d:ℂ)⁻¹ • (bellMatrix d)ᴴ)) i j
  unfold bellSpectral
  rw [Matrix.sum_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    Matrix.conjTranspose_apply,bellProjector,bellMatrix,outer]
  exact Finset.sum_congr rfl (fun u _ => by ring)

def bellHamiltonian : Matrix (Hubs d) (Hubs d) ℂ :=
  bellSpectral d (fun u => (bellEnergy d u:ℂ))

theorem bellHamiltonian_hermitian : (bellHamiltonian d)ᴴ=bellHamiltonian d := by
  unfold bellHamiltonian bellSpectral
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,bellProjector_isHermitian]

def evolutionScalar (θ : ℝ) : ℂ := -(θ:ℂ)*Complex.I

def energyPhase (θ : ℝ) (u : BellLabel d) : ℂ :=
  Complex.exp (evolutionScalar θ*(bellEnergy d u:ℂ))

def bellEvolution (θ : ℝ) : Matrix (Hubs d) (Hubs d) ℂ :=
  bellSpectral d (energyPhase d θ)

theorem bellEvolution_eq_exp (θ : ℝ) :
    bellEvolution d θ=NormedSpace.exp (evolutionScalar θ • bellHamiltonian d) := by
  have h : evolutionScalar θ • bellHamiltonian d =
      bellSpectral d (fun u => evolutionScalar θ*(bellEnergy d u:ℂ)) := by
    unfold bellHamiltonian bellSpectral
    rw [Finset.smul_sum]
    simp only [smul_smul]
  rw [h,bellSpectral_eq_diagonal,Matrix.exp_units_conj,Matrix.exp_diagonal]
  unfold bellEvolution
  rw [bellSpectral_eq_diagonal]
  congr 3
  funext u
  let F (u : BellLabel d) := evolutionScalar θ*(bellEnergy d u:ℂ)
  have he := NormedSpace.map_exp (Pi.evalAlgHom ℂ (fun _ : BellLabel d => ℂ) u)
    (continuous_apply u) F
  exact (congrFun Complex.exp_eq_exp_ℂ (F u)).trans he.symm

lemma energyPhase_star (θ : ℝ) (u : BellLabel d) :
    star (energyPhase d θ u)=Complex.exp (-evolutionScalar θ*(bellEnergy d u:ℂ)) := by
  unfold energyPhase
  change conj (Complex.exp _) = _
  rw [← Complex.exp_conj]
  apply congrArg Complex.exp
  simp [evolutionScalar]

lemma energyPhase_gap (θ : ℝ) (u v : BellLabel d) :
    energyPhase d θ u*star (energyPhase d θ v) =
      Complex.exp (evolutionScalar θ*((bellEnergy d u-bellEnergy d v:ℝ):ℂ)) := by
  rw [energyPhase_star,energyPhase,← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

/-- The physical matrix exponential acts on each Bell block by the
relative phase of its exact two eigenvalues. -/
theorem bellEvolution_blocks (θ : ℝ) (M : Matrix (Hubs d) (Hubs d) ℂ) :
    bellEvolution d θ*M*(bellEvolution d θ)ᴴ=
      ∑ u : BellLabel d, ∑ v : BellLabel d,
        Complex.exp (evolutionScalar θ*((bellEnergy d u-bellEnergy d v:ℝ):ℂ)) •
          (bellProjector d u*M*bellProjector d v) := by
  unfold bellEvolution bellSpectral
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul,bellProjector_isHermitian,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm (star (energyPhase d θ v)) (energyPhase d θ u),energyPhase_gap]

#print axioms bellEnergy_gap
#print axioms bellEvolution_eq_exp
#print axioms bellEvolution_blocks

end
end FastScramblers
