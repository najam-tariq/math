import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Finset Matrix WithLp
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace SeparableVolume
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
set_option linter.unusedSectionVars false

/-- Unnormalized Hilbert–Schmidt norm, independent of the operator-norm
instance chosen for the ambient space of matrices. -/
def hs (A : Matrix I J ℂ) : ℝ := Real.sqrt (∑ i : I,∑ j : J,‖A i j‖^2)

theorem hs_nonneg (A : Matrix I J ℂ) : 0≤hs A := Real.sqrt_nonneg _

theorem hs_sq (A : Matrix I J ℂ) : hs A^2=∑ i : I,∑ j : J,‖A i j‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem hs_adjoint (A : Matrix I J ℂ) : hs Aᴴ=hs A := by
  unfold hs
  simp only [Matrix.conjTranspose_apply,norm_star]
  rw [Finset.sum_comm]

def vNorm (a : I→ℂ) : ℝ := ‖(WithLp.toLp 2 a : EuclideanSpace ℂ I)‖

lemma vNorm_sq (a : I→ℂ) : vNorm a^2=∑ i,‖a i‖^2 := EuclideanSpace.norm_sq_eq _

lemma vNorm_mulVec (A : Matrix I J ℂ) (x : J→ℂ) : vNorm (A *ᵥ x)≤‖A‖*vNorm x :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 x : EuclideanSpace ℂ J)

theorem hs_sq_cols (A : Matrix I J ℂ) : hs A^2=∑ j,vNorm (A.col j)^2 := by
  simp only [hs_sq,vNorm_sq,Matrix.col_apply]
  rw [Finset.sum_comm]

theorem hs_mul_left (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    hs (A*B)≤‖A‖*hs B := by
  apply (sq_le_sq₀ (hs_nonneg _) (mul_nonneg (norm_nonneg _) (hs_nonneg _))).mp
  rw [mul_pow,hs_sq_cols,hs_sq_cols,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have h := vNorm_mulVec A (B.col k)
  have he : (A*B).col k = A *ᵥ B.col k := by
    ext i
    rfl
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem hs_mul_right (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    hs (A*B)≤hs A*‖B‖ := by
  have h := hs_mul_left Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul,hs_adjoint,hs_adjoint,Matrix.l2_opNorm_conjTranspose,mul_comm] at h
  exact h

theorem hs_diagonal (v : I→ℂ) :
    hs (Matrix.diagonal v)=Real.sqrt (∑ i,‖v i‖^2) := by
  unfold hs
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diagonal_apply,apply_ite (fun z : ℂ => ‖z‖^2),norm_zero,
    zero_pow (by decide : (2:ℕ)≠0),Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem trace_mul_hs_bound (A : Matrix I J ℂ) (B : Matrix J I ℂ) :
    ‖(A*B).trace‖≤hs A*hs B := by
  change ‖∑ i : I,∑ j : J,A i j*B j i‖≤_
  rw [← Fintype.sum_prod_type (fun p : I×J => A p.1 p.2*B p.2 p.1)]
  let f := fun p : I×J => ‖A p.1 p.2‖
  let g := fun p : I×J => ‖B p.2 p.1‖
  have hf : (∑ p,f p^2)=hs A^2 := by
    rw [hs_sq,Fintype.sum_prod_type]
  have hg : (∑ p,g p^2)=hs B^2 := by
    rw [hs_sq,Fintype.sum_prod_type,Finset.sum_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hf,hg,← mul_pow] at hcs
  have hsum : ‖∑ p : I×J,A p.1 p.2*B p.2 p.1‖≤∑ p,f p*g p := by
    simpa only [norm_mul,f,g] using (norm_sum_le Finset.univ (fun p : I×J => A p.1 p.2*B p.2 p.1))
  exact hsum.trans ((sq_le_sq₀
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (A i.1 i.2)) (norm_nonneg (B i.2 i.1)))
    (mul_nonneg (hs_nonneg _) (hs_nonneg _))).mp hcs)

theorem opNorm_of_gram (A : Matrix I J ℂ) (hA : Aᴴ*A=1) : ‖A‖≤1 := by
  have h0 : ‖(1 : Matrix J J ℂ)‖≤1 := by
    rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  rw [← hA,Matrix.l2_opNorm_conjTranspose_mul_self,← pow_two] at h0
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h0)

def traceTests (A : Matrix I I ℂ) : Set ℝ :=
  {r | ∃ W : Matrix I I ℂ,‖W‖≤1 ∧ ‖(W*A).trace‖=r}

def traceNorm (A : Matrix I I ℂ) : ℝ := sSup (traceTests A)

lemma zero_mem_traceTests (A : Matrix I I ℂ) : 0∈traceTests A := ⟨0,by simp,by simp⟩

lemma traceTests_bddAbove (A : Matrix I I ℂ) : BddAbove (traceTests A) := by
  have h (W : Matrix I I ℂ) (hW : ‖W‖≤1) : hs W≤hs (1:Matrix I I ℂ) := by
    have hp := hs_mul_left W (1:Matrix I I ℂ)
    rw [Matrix.mul_one] at hp
    exact hp.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (hs_nonneg _))
  refine ⟨hs (1:Matrix I I ℂ)*hs A,?_⟩
  rintro r ⟨W,hW,rfl⟩
  exact (trace_mul_hs_bound _ _).trans (mul_le_mul_of_nonneg_right (h W hW) (hs_nonneg _))

theorem traceNorm_le_iff (A : Matrix I I ℂ) (b : ℝ) :
    traceNorm A≤b ↔ ∀ W : Matrix I I ℂ,‖W‖≤1 → ‖(W*A).trace‖≤b := by
  constructor
  · intro h W hW
    exact (le_csSup (traceTests_bddAbove A) ⟨W,hW,rfl⟩).trans h
  · intro h
    apply csSup_le ⟨0,zero_mem_traceTests A⟩
    rintro r ⟨W,hW,rfl⟩
    exact h W hW

theorem traceNorm_nonneg (A : Matrix I I ℂ) : 0≤traceNorm A :=
  le_csSup (traceTests_bddAbove A) (zero_mem_traceTests A)

theorem traceNorm_add_le (A B : Matrix I I ℂ) : traceNorm (A+B)≤traceNorm A+traceNorm B := by
  apply (traceNorm_le_iff _ _).mpr
  intro W hW
  rw [Matrix.mul_add,Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((traceNorm_le_iff A _).mp le_rfl W hW) ((traceNorm_le_iff B _).mp le_rfl W hW))

theorem traceNorm_neg (A : Matrix I I ℂ) : traceNorm (-A)=traceNorm A := by
  unfold traceNorm
  congr 1
  ext r
  simp [traceTests,Matrix.trace_neg,norm_neg]

theorem traceNorm_sub_symm (A B : Matrix I I ℂ) : traceNorm (A-B)=traceNorm (B-A) := by
  rw [← neg_sub B A,traceNorm_neg]

/-- Schatten Hölder in the precise form needed for the orbit proof,
with only one trace test and one Hilbert–Schmidt factor on each side. -/
theorem traceNorm_mul_le_hs (A : Matrix I J ℂ) (B : Matrix J I ℂ) :
    traceNorm (A*B)≤hs A*hs B := by
  apply (traceNorm_le_iff _ _).mpr
  intro W hW
  rw [← Matrix.mul_assoc]
  have h := (hs_mul_left W A).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (hs_nonneg A))
  exact (trace_mul_hs_bound (W*A) B).trans (mul_le_mul_of_nonneg_right h (hs_nonneg B))

theorem traceNorm_isometry_le (E : Matrix I J ℂ) (hE : Eᴴ*E=1) (M : Matrix J J ℂ) :
    traceNorm (E*M*Eᴴ)≤traceNorm M := by
  apply (traceNorm_le_iff _ _).mpr
  intro W hW
  have hU := opNorm_of_gram E hE
  have hU' : ‖Eᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hh : ‖Eᴴ*W*E‖≤1 := by
    calc
      _ ≤ (‖Eᴴ‖*‖W‖)*‖E‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1*1)*1 := mul_le_mul
        (mul_le_mul hU' hW (norm_nonneg _) zero_le_one) hU (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  rw [← Matrix.mul_assoc W (E*M) Eᴴ,Matrix.trace_mul_comm]
  simpa only [Matrix.mul_assoc] using (traceNorm_le_iff M _).mp le_rfl (Eᴴ*W*E) hh

/-- Orbit continuity at the spectral scale, not the ambient √dimension scale. -/
theorem traceNorm_orbit_sub_le (E : Matrix I J ℂ) (hE : Eᴴ*E=1)
    (U V M : Matrix J J ℂ) (hU : Uᴴ*U=1) (hV : Vᴴ*V=1) :
    traceNorm (E*(U*M*Uᴴ)*Eᴴ-E*(V*M*Vᴴ)*Eᴴ)≤2*hs M*hs (U-V) := by
  have hVop := opNorm_of_gram V hV
  have hUop : ‖Uᴴ‖≤1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact opNorm_of_gram U hU
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  refine (traceNorm_isometry_le E hE _).trans ?_
  have he : U*M*Uᴴ-V*M*Vᴴ=(U-V)*(M*Uᴴ)+(V*M)*(Uᴴ-Vᴴ) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  rw [he]
  have hM₁ : hs (M*Uᴴ)≤hs M := by
    refine (hs_mul_right M Uᴴ).trans ?_
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hUop (hs_nonneg M))
  have hM₂ : hs (V*M)≤hs M := by
    refine (hs_mul_left V M).trans ?_
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hVop (hs_nonneg M))
  have h₁ := (traceNorm_mul_le_hs (U-V) (M*Uᴴ)).trans
    (mul_le_mul_of_nonneg_left hM₁ (hs_nonneg _))
  have h₂ := (traceNorm_mul_le_hs (V*M) (Uᴴ-Vᴴ)).trans
    (mul_le_mul_of_nonneg_right hM₂ (hs_nonneg _))
  rw [← Matrix.conjTranspose_sub,hs_adjoint] at h₂
  rw [← Matrix.conjTranspose_sub]
  calc
    _ ≤ _ := traceNorm_add_le _ _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

#print axioms traceNorm_mul_le_hs
#print axioms traceNorm_orbit_sub_le
end
end SeparableVolume
