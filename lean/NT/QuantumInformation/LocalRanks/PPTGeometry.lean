import NT.QuantumInformation.LocalRanks.SeparableVolumeLower

open Matrix Finset MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

/-- Transpose only the second subsystem, in the physical product basis. -/
def partialTranspose (M : Matrix (A×D) (A×D) ℂ) : Matrix (A×D) (A×D) ℂ :=
  fun i j => M (i.1,j.2) (j.1,i.2)

def partialTransposeIndex (A D : Type*) : ((A×D)×(A×D))≃((A×D)×(A×D)) where
  toFun ij := ((ij.1.1,ij.2.2),(ij.2.1,ij.1.2))
  invFun ij := ((ij.1.1,ij.2.2),(ij.2.1,ij.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem partialTranspose_adjoint (M : DensityMatrix A D) :
    (partialTranspose M)ᴴ=partialTranspose Mᴴ := by
  ext i j
  rfl

theorem partialTranspose_sub (M Q : DensityMatrix A D) :
    partialTranspose (M-Q)=partialTranspose M-partialTranspose Q := rfl

theorem partialTranspose_one : partialTranspose (1:DensityMatrix A D)=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [partialTranspose,Matrix.one_apply,eq_comm,Prod.mk.injEq]

theorem partialTranspose_hs (M : DensityMatrix A D) : hs (partialTranspose M)=hs M := by
  apply (sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _)).mp
  rw [hs_sq,hs_sq]
  change (∑ i : A×D,∑ j : A×D,‖M (i.1,j.2) (j.1,i.2)‖^2)=
    ∑ i : A×D,∑ j : A×D,‖M i j‖^2
  exact (Fintype.sum_prod_type (fun ij : (A×D)×(A×D) =>
    ‖M (ij.1.1,ij.2.2) (ij.2.1,ij.1.2)‖^2)).symm.trans
      (((partialTransposeIndex A D).sum_comp (fun ij => ‖M ij.1 ij.2‖^2)).trans
        (Fintype.sum_prod_type (fun ij : (A×D)×(A×D) => ‖M ij.1 ij.2‖^2)))

/-- The partial transpose can be moved to either side of a trace
test without a norm loss. -/
theorem trace_partialTranspose_pair (M W : DensityMatrix A D) :
    (partialTranspose M*W).trace=(M*partialTranspose W).trace := by
  change (∑ i : A×D,∑ j : A×D,M (i.1,j.2) (j.1,i.2)*W j i)=
    ∑ i : A×D,∑ j : A×D,M i j*W (j.1,i.2) (i.1,j.2)
  let f := fun ij : (A×D)×(A×D) => M ij.1 ij.2*W (ij.2.1,ij.1.2) (ij.1.1,ij.2.2)
  exact (Fintype.sum_prod_type (fun ij : (A×D)×(A×D) =>
    M (ij.1.1,ij.2.2) (ij.2.1,ij.1.2)*W ij.2 ij.1)).symm.trans
      (((partialTransposeIndex A D).sum_comp f).trans (Fintype.sum_prod_type f))

lemma pureOf_hs {I : Type*} [Fintype I] [DecidableEq I] (v : I→ℂ) :
    hs (pureOf v)=(vNorm v)^2 := by
  apply (sq_eq_sq₀ (hs_nonneg _) (sq_nonneg _)).mp
  rw [hs_sq,pow_two (vNorm v^2),vNorm_sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pureOf,Matrix.vecMulVec_apply,Pi.star_apply,norm_mul,norm_star,mul_pow,Finset.mul_sum]

/-- Hilbert–Schmidt Lipschitz bound for an orbit trace probe. On the
partially transposed unit rank-one probe, the Hilbert–Schmidt factor
below is exactly one. -/
theorem fullOrbit_traceProbe_lipschitz (M W : DensityMatrix A D) (U V : FullU A D) :
    ‖((fullOrbit M U-fullOrbit M V)*W).trace‖≤
      2*‖M‖*hs W*hs ((U:DensityMatrix A D)-(V:DensityMatrix A D)) := by
  let u := (U:DensityMatrix A D)
  let v := (V:DensityMatrix A D)
  have hU : ‖uᴴ‖≤1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact opNorm_of_gram _ (matU_gram U)
  have hV : ‖v‖≤1 := opNorm_of_gram _ (matU_gram V)
  have he : fullOrbit M U-fullOrbit M V=(u-v)*M*uᴴ+v*M*(u-v)ᴴ := by
    unfold fullOrbit
    change u*M*uᴴ-v*M*vᴴ=_
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.conjTranspose_sub,Matrix.mul_assoc]
    abel
  have h₁ : (((u-v)*M*uᴴ)*W).trace=(M*(uᴴ*W)*(u-v)).trace := by
    rw [Matrix.mul_assoc ((u-v)*M),Matrix.trace_mul_cycle,Matrix.trace_mul_cycle]
  have h₂ : ((v*M*(u-v)ᴴ)*W).trace=((W*v)*M*(u-v)ᴴ).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hL : hs (M*(uᴴ*W))≤‖M‖*hs W := by
    refine (hs_mul_left _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (hs_mul_left _ _).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hU (hs_nonneg W)
  have hR : hs ((W*v)*M)≤hs W*‖M‖ := by
    refine (hs_mul_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hs_mul_right _ _).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hV (hs_nonneg W)
  rw [he,Matrix.add_mul,Matrix.trace_add,h₁,h₂]
  have hL' := (trace_mul_hs_bound (M*(uᴴ*W)) (u-v)).trans
    (mul_le_mul_of_nonneg_right hL (hs_nonneg _))
  have hR' := (trace_mul_hs_bound ((W*v)*M) (u-v)ᴴ).trans
    (mul_le_mul_of_nonneg_right hR (hs_nonneg _))
  rw [hs_adjoint] at hR'
  exact ((norm_add_le _ _).trans (add_le_add hL' hR')).trans_eq (by ring)

def pptProbe (M : DensityMatrix A D) (v : A×D→ℂ) (U : FullU A D) : ℝ :=
  vectorTest (partialTranspose (fullOrbit M U)) v

theorem pptProbe_lipschitz (M : DensityMatrix A D) (v : A×D→ℂ) (hv : vNorm v=1)
    (U V : FullU A D) :
    |pptProbe M v U-pptProbe M v V|≤
      2*‖M‖*hs ((U:DensityMatrix A D)-(V:DensityMatrix A D)) := by
  let W := pureOf v
  have h W' : vectorTest W' v=(W'*W).trace.re := by
    unfold vectorTest W pureOf
    rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  unfold pptProbe
  rw [h,h,← Complex.sub_re,← Matrix.trace_sub,← Matrix.sub_mul,← partialTranspose_sub,
    trace_partialTranspose_pair]
  have hr := fullOrbit_traceProbe_lipschitz M (partialTranspose W) U V
  rw [partialTranspose_hs,pureOf_hs,hv,one_pow,mul_one] at hr
  exact (Complex.abs_re_le_norm _).trans hr

#print axioms partialTranspose_hs
#print axioms trace_partialTranspose_pair
#print axioms pptProbe_lipschitz
end
end SeparableVolume
