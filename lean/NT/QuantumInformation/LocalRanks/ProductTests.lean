import NT.QuantumInformation.LocalRanks.ProductNets
import NT.QuantumInformation.LocalRanks.SeparableDistance

open Finset Matrix WithLp
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {I A D : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

lemma dot_bound (x y : I→ℂ) : ‖star x ⬝ᵥ y‖≤vNorm x*vNorm y := by
  rw [dotProduct_comm]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,vNorm] using
    (norm_inner_le_norm (𝕜:=ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ I)
      (WithLp.toLp 2 y : EuclideanSpace ℂ I))

lemma vNorm_star (v : I→ℂ) : vNorm (star v)=vNorm v := by
  apply (sq_eq_sq₀ (show 0≤vNorm (star v) from norm_nonneg _)
    (show 0≤vNorm v from norm_nonneg _)).mp
  simp only [vNorm_sq,Pi.star_apply,norm_star]

/-- The operator norm never exceeds the unnormalized HS norm. -/
theorem operator_le_hs (W : Matrix I I ℂ) : ‖W‖≤hs W := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (hs_nonneg _) (fun a => ?_)
  let x := WithLp.ofLp a
  change vNorm (W *ᵥ x)≤hs W*vNorm x
  apply (sq_le_sq₀ (show 0≤vNorm (W *ᵥ x) from norm_nonneg _)
    (mul_nonneg (hs_nonneg _) (show 0≤vNorm x from norm_nonneg _))).mp
  rw [vNorm_sq,mul_pow,hs_sq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := dot_bound (star (W i)) x
  rw [vNorm_star,star_star] at h
  rw [← vNorm_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

def vectorTest (W : Matrix I I ℂ) (x : I→ℂ) : ℝ :=
  (star x ⬝ᵥ (W *ᵥ x)).re

lemma vectorTest_norm (W : Matrix I I ℂ) (x : I→ℂ) :
    |vectorTest W x|≤‖W‖*(vNorm x)^2 := by
  unfold vectorTest
  exact ((Complex.abs_re_le_norm _).trans (dot_bound _ _)).trans
    ((mul_le_mul_of_nonneg_left (vNorm_mulVec _ _) (show 0≤vNorm x from norm_nonneg _)).trans_eq (by ring))

theorem vectorTest_matrix_diff (W T : Matrix I I ℂ) (x : I→ℂ) :
    |vectorTest W x-vectorTest T x|≤‖W-T‖*(vNorm x)^2 := by
  convert vectorTest_norm (W-T) x using 1
  simp only [vectorTest,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem vectorTest_vector_diff (W : Matrix I I ℂ) (x y : I→ℂ) :
    |vectorTest W x-vectorTest W y|≤‖W‖*(vNorm x+vNorm y)*vNorm (x-y) := by
  have he : (star x ⬝ᵥ (W *ᵥ x))-(star y ⬝ᵥ (W *ᵥ y)) =
      (star (x-y) ⬝ᵥ (W *ᵥ x))+(star y ⬝ᵥ (W *ᵥ (x-y))) := by
    simp only [star_sub,sub_dotProduct,Matrix.mulVec_sub,dotProduct_sub]
    abel
  have h₁ := (dot_bound (x-y) (W *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (vNorm_mulVec W x) (norm_nonneg _))
  have h₂ := (dot_bound y (W *ᵥ (x-y))).trans
    (mul_le_mul_of_nonneg_left (vNorm_mulVec W (x-y)) (norm_nonneg _))
  unfold vectorTest
  rw [← Complex.sub_re,he]
  exact ((Complex.abs_re_le_norm _).trans (norm_add_le _ _)).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

lemma vNorm_tensor (a : A→ℂ) (b : D→ℂ) :
    vNorm (tensorVector a b)=vNorm a*vNorm b := by
  apply (sq_eq_sq₀ (show 0≤vNorm (tensorVector a b) from norm_nonneg _)
    (mul_nonneg (show 0≤vNorm a from norm_nonneg _) (show 0≤vNorm b from norm_nonneg _))).mp
  rw [mul_pow,vNorm_sq,vNorm_sq,vNorm_sq,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tensorVector,norm_mul,mul_pow,Finset.mul_sum]

lemma vNorm_add_le (x y : I→ℂ) : vNorm (x+y)≤vNorm x+vNorm y := by
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ I) (WithLp.toLp 2 y)

lemma vNorm_sub_tensor (a a' : A→ℂ) (b b' : D→ℂ) :
    vNorm (tensorVector a b-tensorVector a' b')≤
      vNorm (a-a')*vNorm b+vNorm a'*vNorm (b-b') := by
  have he : tensorVector a b-tensorVector a' b' = tensorVector (a-a') b+tensorVector a' (b-b') := by
    funext i
    simp only [tensorVector,Pi.sub_apply,Pi.add_apply]
    ring
  rw [he]
  exact (vNorm_add_le _ _).trans_eq (by rw [vNorm_tensor,vNorm_tensor])

lemma trace_productPure_test (W : DensityMatrix A D) (a : A→ℂ) (b : D→ℂ) :
    pairing W (vecMulVec (tensorVector a b) (star (tensorVector a b)))=
      vectorTest W (tensorVector a b) := by
  unfold pairing vectorTest
  rw [Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]

def sphereCoordinates {X : Type*} [Fintype X] (x : ComplexUnitSphere X) : X→ℂ :=
  WithLp.ofLp x.1

lemma vNorm_sphereCoordinates {X : Type*} [Fintype X] [DecidableEq X] (x : ComplexUnitSphere X) :
    vNorm (sphereCoordinates x)=1 := by
  unfold vNorm sphereCoordinates
  rw [WithLp.toLp_ofLp]
  exact mem_sphere_zero_iff_norm.mp x.2

lemma vNorm_sub_sphereCoordinates {X : Type*} [Fintype X] [DecidableEq X]
    (x y : ComplexUnitSphere X) : vNorm (sphereCoordinates x-sphereCoordinates y)=dist x y := by
  change ‖(WithLp.toLp 2 (WithLp.ofLp x.1-WithLp.ofLp y.1) : EuclideanSpace ℂ X)‖=dist x.1 y.1
  rw [WithLp.toLp_sub,WithLp.toLp_ofLp,WithLp.toLp_ofLp,dist_eq_norm]

lemma sphere_of_squaredSize {X : Type*} [Fintype X] [DecidableEq X]
    (x : X→ℂ) (hx : squaredSize x=1) :
    ∃ u : ComplexUnitSphere X,sphereCoordinates u=x := by
  have h : vNorm x=1 := by
    apply (sq_eq_sq₀ (show 0≤vNorm x from norm_nonneg _) zero_le_one).mp
    rw [vNorm_sq,one_pow]
    exact hx
  exact ⟨⟨WithLp.toLp 2 x,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩

def productTest (W : DensityMatrix A D) (ab : ComplexUnitSphere A×ComplexUnitSphere D) : ℝ :=
  vectorTest W (tensorVector (sphereCoordinates ab.1) (sphereCoordinates ab.2))

/-- Local Euclidean nets control every pure product input, with no
dependence of the approximation loss on the ambient matrix dimension. -/
theorem pureProduct_bound_from_net (W : DensityMatrix A D) {s δ : ℝ}
    (hW : ‖W‖≤2) (_hδ : 0≤δ)
    (P : Finset (ComplexUnitSphere A)) (R : Finset (ComplexUnitSphere D))
    (hP : ∀ x,∃ x'∈P,dist x x'≤δ) (hR : ∀ y,∃ y'∈R,dist y y'≤δ)
    (h : ∀ a∈P,∀ b∈R,productTest W (a,b)≤s) :
    ∀ M∈productPureDensities,pairing W M≤s+8*δ := by
  rintro M ⟨x,y,hx,hy,rfl⟩
  obtain ⟨a,ha⟩ := sphere_of_squaredSize x hx
  obtain ⟨b,hb⟩ := sphere_of_squaredSize y hy
  obtain ⟨a',ha',hda⟩ := hP a
  obtain ⟨b',hb',hdb⟩ := hR b
  let z := tensorVector (sphereCoordinates a) (sphereCoordinates b)
  let z' := tensorVector (sphereCoordinates a') (sphereCoordinates b')
  have hz : vNorm z=1 := by simp [z,vNorm_tensor,vNorm_sphereCoordinates]
  have hz' : vNorm z'=1 := by simp [z',vNorm_tensor,vNorm_sphereCoordinates]
  have hd : vNorm (z-z')≤2*δ := by
    apply (vNorm_sub_tensor _ _ _ _).trans
    rw [vNorm_sphereCoordinates,vNorm_sphereCoordinates,mul_one,one_mul,
      vNorm_sub_sphereCoordinates,vNorm_sub_sphereCoordinates]
    linarith only [hda,hdb]
  have htest := (vectorTest_vector_diff W z z').trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hW (by positivity : 0≤vNorm z+vNorm z')) hd
      (norm_nonneg _) (by positivity))
  rw [hz,hz'] at htest
  have hh : vectorTest W z'≤s := h a' ha' b' hb'
  rw [trace_productPure_test,← ha,← hb]
  change vectorTest W z≤_
  linarith only [(abs_le.mp htest).2,hh]

#print axioms operator_le_hs
#print axioms vectorTest_vector_diff
#print axioms pureProduct_bound_from_net
end
end SeparableVolume
