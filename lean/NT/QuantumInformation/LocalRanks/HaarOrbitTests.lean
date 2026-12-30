import NT.QuantumInformation.LocalRanks.HaarDiagonalMean
import NT.QuantumInformation.LocalRanks.ProductTests

open Matrix Finset MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D J : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]

def orbitWitness (E : Matrix (A×D) J ℂ) (a : J→ℝ) (U : MatU J) : DensityMatrix A D :=
  tailObservable (E*(U:Matrix J J ℂ)) a

def orbitState (E : Matrix (A×D) J ℂ) (Q : DensityMatrix A D) (a : J→ℝ) (U : MatU J) :
    DensityMatrix A D :=
  Q+tailSpectrum (E*(U:Matrix J J ℂ)) a

theorem orbitEmbed_gram (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1) (U : MatU J) :
    (E*(U:Matrix J J ℂ))ᴴ*(E*(U:Matrix J J ℂ))=1 := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ,
    hE,Matrix.one_mul,matU_gram U]

lemma orbit_matrix_form (E : Matrix (A×D) J ℂ) (M : Matrix J J ℂ) (U : MatU J) :
    (E*(U:Matrix J J ℂ))*M*(E*(U:Matrix J J ℂ))ᴴ =
      E*((U:Matrix J J ℂ)*M*(U:Matrix J J ℂ)ᴴ)*Eᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem orbitWitness_norm (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1) (a : J→ℝ) (U : MatU J) :
    ‖orbitWitness E a U‖≤2 := tailObservable_opNorm_le _ (orbitEmbed_gram E hE U) a

private lemma sandwiched_difference_bound
    (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1) (T : Matrix J J ℂ) :
    ‖E*T*Eᴴ‖≤‖T‖ := by
  have hL := opNorm_of_gram E hE
  have hR : ‖Eᴴ‖≤1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc
    _ ≤ (‖E‖*‖T‖)*‖Eᴴ‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1*‖T‖)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem orbitWitness_sub_bound (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1) (a : J→ℝ) (U V : MatU J) :
    ‖orbitWitness E a U-orbitWitness E a V‖≤4*hs ((U:Matrix J J ℂ)-(V:Matrix J J ℂ)) := by
  let u := (U:Matrix J J ℂ)
  let v := (V:Matrix J J ℂ)
  let W := diagonalWitness a
  change ‖tailObservable (E*u) a-tailObservable (E*v) a‖≤_
  unfold tailObservable
  rw [orbit_matrix_form E W U,orbit_matrix_form E W V,← Matrix.sub_mul,← Matrix.mul_sub]
  refine (sandwiched_difference_bound E hE _).trans ?_
  have he : u*W*uᴴ-v*W*vᴴ=(u-v)*(W*uᴴ)+(v*W)*(u-v)ᴴ := by
    simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  have hW := diagonalWitness_opNorm_le a
  have hu : ‖uᴴ‖≤1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact opNorm_of_gram u (matU_gram U)
  have hv := opNorm_of_gram v (matU_gram V)
  have hleft : ‖W*uᴴ‖≤2 := (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [mul_one] using (mul_le_mul hW hu (norm_nonneg _) (by norm_num)))
  have hright : ‖v*W‖≤2 := (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [one_mul] using (mul_le_mul hv hW (norm_nonneg _) zero_le_one))
  change ‖u*W*uᴴ-v*W*vᴴ‖≤4*hs (u-v)
  rw [he]
  have h₁ := (Matrix.l2_opNorm_mul (u-v) (W*uᴴ)).trans
    (mul_le_mul (operator_le_hs (u-v)) hleft (norm_nonneg _) (hs_nonneg _))
  have h₂ := (Matrix.l2_opNorm_mul (v*W) (u-v)ᴴ).trans
    (mul_le_mul hright (operator_le_hs (u-v)ᴴ) (norm_nonneg _) (by norm_num))
  rw [hs_adjoint] at h₂
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

lemma continuous_orbitWitness (E : Matrix (A×D) J ℂ) (a : J→ℝ) :
    Continuous (orbitWitness E a) := by
  have h : Continuous (fun U : MatU J => E*(U:Matrix J J ℂ)) :=
    continuous_const.matrix_mul continuous_subtype_val
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

lemma continuous_vectorTest (x : A×D→ℂ) : Continuous (fun M : DensityMatrix A D => vectorTest M x) := by
  unfold vectorTest
  apply Complex.continuous_re.comp
  unfold dotProduct
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const))

theorem continuous_productProbe (E : Matrix (A×D) J ℂ) (a : J→ℝ)
    (ab : ComplexUnitSphere A×ComplexUnitSphere D) :
    Continuous (fun U => productTest (orbitWitness E a U) ab) :=
  (continuous_vectorTest _).comp (continuous_orbitWitness E a)

theorem productProbe_hs_bound (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1)
    (a : J→ℝ) (ab : ComplexUnitSphere A×ComplexUnitSphere D) (U V : MatU J) :
    |productTest (orbitWitness E a U) ab-productTest (orbitWitness E a V) ab|≤
      4*hs ((U:Matrix J J ℂ)-(V:Matrix J J ℂ)) := by
  unfold productTest
  have h := vectorTest_matrix_diff (orbitWitness E a U) (orbitWitness E a V)
    (tensorVector (sphereCoordinates ab.1) (sphereCoordinates ab.2))
  simp only [vNorm_tensor,vNorm_sphereCoordinates,mul_one,one_pow] at h
  exact h.trans (orbitWitness_sub_bound E hE a U V)

theorem productProbe_mean_zero [Nonempty J] (E : Matrix (A×D) J ℂ) (a : J→ℝ)
    (ab : ComplexUnitSphere A×ComplexUnitSphere D) :
    ∫ U,productTest (orbitWitness E a U) ab ∂unitaryHaar J=0 := by
  let x := tensorVector (sphereCoordinates ab.1) (sphereCoordinates ab.2)
  let M := Matrix.vecMulVec x (star x)
  have h (U : MatU J) : productTest (orbitWitness E a U) ab =
      matrixProbe M (orbitWitness E a U) :=
    (trace_productPure_test _ _ _).symm
  simp_rw [h]
  exact haar_centered_diagonal_mean E M (centeredSign a) (centeredSign_sum a)

lemma continuous_hs_of_matrix {X : Type*} [TopologicalSpace X] {M : X→DensityMatrix A D}
    (h : Continuous M) : Continuous fun x => hs (M x) := by
  unfold hs
  exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => (h.matrix_elem i j).norm.pow _)

theorem continuous_sepDistance [Nonempty A] [Nonempty D] :
    Continuous (sepDistance (A:=A) (D:=D)) := by
  rw [continuous_iff_continuousAt]
  intro M
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : Continuous fun N : DensityMatrix A D => hs (N-M)*hs (1:DensityMatrix A D) :=
    (continuous_hs_of_matrix (continuous_id.sub continuous_const)).mul continuous_const
  have h0 : Tendsto (fun N : DensityMatrix A D => hs (N-M)*hs (1:DensityMatrix A D)) (𝓝 M) (𝓝 0) := by
    simpa only [sub_self,hs,Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,Real.sqrt_zero,
      zero_mul] using hh.continuousAt.tendsto (x:=M)
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) h0
  rw [Real.dist_eq]
  exact (sepDistance_abs_sub_le N M).trans (by
    simpa only [Matrix.mul_one] using traceNorm_mul_le_hs (N-M) (1:DensityMatrix A D))

theorem continuous_orbitDistance [Nonempty A] [Nonempty D]
    (E : Matrix (A×D) J ℂ) (Q : DensityMatrix A D) (a : J→ℝ) :
    Continuous (fun U => sepDistance (orbitState E Q a U)) := by
  have h : Continuous (fun U : MatU J => E*(U:Matrix J J ℂ)) :=
    continuous_const.matrix_mul continuous_subtype_val
  exact continuous_sepDistance.comp
    (continuous_const.add ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose))

theorem orbitDistance_hs_bound [Nonempty A] [Nonempty D] {n : ℕ} (hn : 0<n)
    (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1) (Q : DensityMatrix A D)
    (a : J→ℝ) (ha : (∑ i,(a i)^2)≤4/(n:ℝ)) (U V : MatU J) :
    |sepDistance (orbitState E Q a U)-sepDistance (orbitState E Q a V)|≤
      (4/Real.sqrt (n:ℝ))*hs ((U:Matrix J J ℂ)-(V:Matrix J J ℂ)) := by
  unfold orbitState tailSpectrum
  rw [orbit_matrix_form E _ U,orbit_matrix_form E _ V]
  exact sepDistance_orbit_lipschitz n hn E hE Q a ha _ _ (matU_gram U) (matU_gram V)

#print axioms productProbe_mean_zero
#print axioms productProbe_hs_bound
#print axioms continuous_sepDistance
#print axioms orbitDistance_hs_bound
end
end SeparableVolume
