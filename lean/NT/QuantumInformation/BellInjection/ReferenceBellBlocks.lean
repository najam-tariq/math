import NT.QuantumInformation.BellInjection.MixedBathEvolution
import NT.QuantumInformation.BellInjection.PartialTraceNorm

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {R : Type*} [Fintype R] [DecidableEq R]

abbrev RefHubs (R : Type*) (d : ℕ) := R×Hubs d

def extendHub (P : Matrix (Hubs d) (Hubs d) ℂ) : Matrix (RefHubs R d) (RefHubs R d) ℂ :=
  (Matrix.blockDiagonal (fun _ : R => P)).submatrix (Equiv.prodComm R (Hubs d)) (Equiv.prodComm R (Hubs d))

lemma extendHub_apply (P : Matrix (Hubs d) (Hubs d) ℂ) (x y : RefHubs R d) :
    extendHub d P x y = if x.1=y.1 then P x.2 y.2 else 0 := by
  rfl

lemma extendHub_opNorm_le (P : Matrix (Hubs d) (Hubs d) ℂ) :
    ‖(extendHub d P : Matrix (RefHubs R d) (RefHubs R d) ℂ)‖≤‖P‖ :=
  (opNorm_reindex _ _).trans (opNorm_blockDiagonal_le _ (norm_nonneg _) (fun _ => le_rfl))

lemma extendHub_hermitian (P : Matrix (Hubs d) (Hubs d) ℂ) (hP : Pᴴ=P) :
    (extendHub d P : Matrix (RefHubs R d) (RefHubs R d) ℂ)ᴴ=extendHub d P := by
  ext x y
  rw [Matrix.conjTranspose_apply,extendHub_apply,extendHub_apply]
  have h₀ : star (P y.2 x.2)=P x.2 y.2 := congrArg (fun M : Matrix (Hubs d) (Hubs d) ℂ => M x.2 y.2) hP
  by_cases h : x.1=y.1
  · rw [if_pos h.symm,if_pos h,h₀]
  · rw [if_neg (Ne.symm h),if_neg h,star_zero]

def hubSlice (M : Matrix (RefHubs R d) (RefHubs R d) ℂ) (r s : R) :
    Matrix (Hubs d) (Hubs d) ℂ := fun x y => M (r,x) (s,y)

lemma extendHub_mul_entry (P : Matrix (Hubs d) (Hubs d) ℂ)
    (M : Matrix (RefHubs R d) (RefHubs R d) ℂ) (x y : RefHubs R d) :
    (extendHub d (R := R) P*M : Matrix (RefHubs R d) (RefHubs R d) ℂ) x y = (P*hubSlice d M x.1 y.1) x.2 y.2 := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  have h (r : R) : (∑ z : Hubs d, extendHub d P x (r,z)*M (r,z) y) =
      if x.1=r then ∑ z : Hubs d,P x.2 z*M (r,z) y else 0 := by
    by_cases hr : x.1=r <;> simp [extendHub_apply,hr]
  simp_rw [h,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem extendHub_sandwich_entry (P Q : Matrix (Hubs d) (Hubs d) ℂ)
    (M : Matrix (RefHubs R d) (RefHubs R d) ℂ) (x y : RefHubs R d) :
    ((extendHub d (R := R) P)*M*(extendHub d (R := R) Q) : Matrix (RefHubs R d) (RefHubs R d) ℂ) x y = (P*hubSlice d M x.1 y.1*Q) x.2 y.2 := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  have h (r : R) : (∑ z : Hubs d,(extendHub d (R := R) P*M : Matrix (RefHubs R d) (RefHubs R d) ℂ) x (r,z)*extendHub d Q (r,z) y) =
      if r=y.1 then ∑ z : Hubs d,(P*hubSlice d M x.1 r) x.2 z*Q z y.2 else 0 := by
    by_cases hr : r=y.1 <;> simp [extendHub_apply,hr,extendHub_mul_entry]
  simp_rw [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def liftInput (ψ : R×Site d→ℂ) (c : Site d) (x : RefHubs R d) : ℂ :=
  if x.2.2=c then ψ (x.1,x.2.1) else 0

lemma liftInput_size (ψ : R×Site d→ℂ) (c : Site d) :
    euclideanSize (liftInput d ψ c)=euclideanSize ψ := by
  apply (sq_eq_sq₀ (euclideanSize_nonneg _) (euclideanSize_nonneg _)).mp
  simp only [euclideanSize_sq]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [liftInput,apply_ite (fun z : ℂ => ‖z‖),apply_ite (fun z : ℝ => z^2),norm_zero,zero_pow (by decide : 2≠0),
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

def preparedReference (ψ : R×Site d→ℂ) : Matrix (RefHubs R d) (RefHubs R d) ℂ :=
  fun x y => appendMixedHub d (referenceSlice d (outer ψ ψ) x.1 y.1) x.2 y.2

lemma preparedReference_outer (ψ : R×Site d→ℂ) :
    preparedReference d ψ = ∑ c : Site d, (d:ℂ)⁻¹ • outer (liftInput d ψ c) (liftInput d ψ c) := by
  ext x y
  unfold preparedReference appendMixedHub referenceSlice
  rw [Matrix.sum_apply]
  by_cases h : x.2.2=y.2.2
  · rw [if_pos h]
    have he (c : Site d) : ((d:ℂ)⁻¹ • outer (liftInput d ψ c) (liftInput d ψ c)) x y =
        if x.2.2=c then (outer ψ ψ) (x.1,x.2.1) (y.1,y.2.1)/(d:ℂ) else 0 := by
      by_cases hc : x.2.2=c
      · have hc' : y.2.2=c := h.symm.trans hc
        simp only [Matrix.smul_apply,smul_eq_mul,outer,liftInput,if_pos hc,if_pos hc']
        ring
      · simp [Matrix.smul_apply,outer,liftInput,hc]
    simp only [he,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : x.2.2=c
    · have hc' : y.2.2≠c := fun hc' => h (hc.trans hc'.symm)
      simp [Matrix.smul_apply,outer,liftInput,hc']
    · simp [Matrix.smul_apply,outer,liftInput,hc]

lemma mul_outer {X : Type*} [Fintype X] (W : Matrix X X ℂ) (a b : X→ℂ) :
    W*outer a b=outer (W *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply,outer,Matrix.mulVec,dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma outer_mul_conjTranspose {X : Type*} [Fintype X] (W : Matrix X X ℂ) (a b : X→ℂ) :
    outer a b*Wᴴ=outer a (W *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply,outer,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,star_sum,
    StarMul.star_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def refBellBlock (ψ : R×Site d→ℂ) (u v : BellLabel d) :
    Matrix (RefHubs R d) (RefHubs R d) ℂ :=
  extendHub d (bellProjector d u)*preparedReference d ψ*extendHub d (bellProjector d v)

/-- The reference is not counted as a physical site. Even with that
reference retained, each u,v Bell block of the normalized input has
dual trace norm at most one. -/
theorem refBellBlock_traceBound (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1)
    (u v : BellLabel d) : TraceBound (refBellBlock d ψ u v) 1 := by
  let P : Matrix (RefHubs R d) (RefHubs R d) ℂ := extendHub d (bellProjector d u)
  let Q : Matrix (RefHubs R d) (RefHubs R d) ℂ := extendHub d (bellProjector d v)
  have hP : ‖P‖≤1 := (extendHub_opNorm_le d _).trans
    (hermitian_idempotent_opNorm (bellProjector_isHermitian d u) (by rw [bellProjector_mul,if_pos rfl]))
  have hQ : ‖Q‖≤1 := (extendHub_opNorm_le d _).trans
    (hermitian_idempotent_opNorm (bellProjector_isHermitian d v) (by rw [bellProjector_mul,if_pos rfl]))
  have hQ' : Qᴴ=Q := extendHub_hermitian d _ (bellProjector_isHermitian d v)
  let a (c : Site d) := liftInput d ψ c
  let K (c : Site d) := (d:ℂ)⁻¹ • outer (P *ᵥ a c) (Q *ᵥ a c)
  have h (c : Site d) : TraceBound (K c) (1/(d:ℝ)) := by
    have hPc : euclideanSize (P *ᵥ a c)≤1 := by
      refine (euclideanSize_mulVec P (a c)).trans ?_
      have hsize : euclideanSize (a c)≤1 := (liftInput_size d ψ c).trans_le hψ
      simpa only [one_mul] using mul_le_mul hP hsize (euclideanSize_nonneg _) (by norm_num)
    have hQc : euclideanSize (Q *ᵥ a c)≤1 := by
      refine (euclideanSize_mulVec Q (a c)).trans ?_
      have hsize : euclideanSize (a c)≤1 := (liftInput_size d ψ c).trans_le hψ
      simpa only [one_mul] using mul_le_mul hQ hsize (euclideanSize_nonneg _) (by norm_num)
    have ht := (traceBound_outer (P *ᵥ a c) (Q *ᵥ a c)).smul ((d:ℂ)⁻¹)
    refine ht.mono ?_
    rw [norm_inv,Complex.norm_natCast,one_div]
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using mul_le_mul hPc hQc (euclideanSize_nonneg _) (by norm_num))
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)
  change TraceBound (P*preparedReference d ψ*Q) 1
  have hS (c : Site d) : P*outer (a c) (a c)*Q=outer (P *ᵥ a c) (Q *ᵥ a c) := by
    rw [mul_outer]
    calc
      _ = outer (P *ᵥ a c) (a c)*Qᴴ := congrArg (fun Z => outer (P *ᵥ a c) (a c)*Z) hQ'.symm
      _ = _ := outer_mul_conjTranspose Q _ _
  have he : P*preparedReference d ψ*Q=∑ c : Site d,K c := by
    rw [preparedReference_outer,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    change P*((d:ℂ)⁻¹ • outer (a c) (a c))*Q=(d:ℂ)⁻¹ • outer (P *ᵥ a c) (Q *ᵥ a c)
    rw [mul_smul_comm,smul_mul_assoc,hS]
  rw [he]
  have htot := TraceBound.sum Finset.univ K (fun _ => 1/(d:ℝ)) (fun c _ => h c)
  have hd : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rwa [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,one_div,mul_inv_cancel₀ hd] at htot

#print axioms preparedReference_outer
#print axioms refBellBlock_traceBound

end
end FastScramblers
