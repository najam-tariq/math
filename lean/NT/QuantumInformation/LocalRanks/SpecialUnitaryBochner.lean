import NT.QuantumInformation.LocalRanks.SpecialUnitaryDiffusion
import NT.QuantumInformation.LocalRanks.SpecialUnitaryFrame

open Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ

private theorem smooth_diff {f : M → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  (contDiff_infty_iff_fderiv.mp hf).1

/-- The directional evaluations of a fixed smooth test are real linear in the
chosen tangent direction. -/
def suDeriveLinear (f : M → ℝ) (A : M) : S →ₗ[ℝ] ℝ where
  toFun X := suDerive X f A
  map_add' X Y := by
    unfold suDerive
    simp only [suLeftVector_apply, Submodule.coe_add, Matrix.mul_add, map_add]
  map_smul' r X := by
    unfold suDerive
    simp only [suLeftVector_apply, Submodule.coe_smul, Matrix.mul_smul, map_smul, RingHom.id_apply]

theorem suDerive_basis (b : Module.Basis ι ℝ S) (X : S) (f : M → ℝ) (A : M) :
    suDerive X f A = ∑ i, b.repr X i * suDerive (b i) f A := by
  have h := congrArg (suDeriveLinear f A) (b.sum_repr X)
  simpa only [map_sum, map_smul, smul_eq_mul, suDeriveLinear, LinearMap.coe_mk, AddHom.coe_mk] using h.symm

theorem suDerive_add_fun (X : S) {f g : M → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (A : M) :
    suDerive X (fun B => f B + g B) A = suDerive X f A + suDerive X g A := by
  unfold suDerive
  change (fderiv ℝ (f + g) A) (suLeftVector X A) = _
  rw [fderiv_add (hf A) (hg A), ContinuousLinearMap.add_apply]

private theorem suDerive_const_mul_fun (X : S) (c : ℝ) {f : M → ℝ} (hf : Differentiable ℝ f)
    (A : M) : suDerive X (fun B => c * f B) A = c * suDerive X f A := by
  unfold suDerive
  rw [fderiv_const_mul (hf A) c, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem skew_symm_sum_eq_zero (a h : ι → ι → ℝ)
    (ha : ∀ i j, a i j + a j i = 0) (hh : ∀ i j, h i j = h j i) :
    (∑ i, ∑ j, a i j * h i j) = 0 := by
  have he : (∑ i, ∑ j, a i j * h i j) = -(∑ i, ∑ j, a i j * h i j) := calc
    _ = ∑ i, ∑ j, a j i * h j i := Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [hh j i]
      have hji : a j i = -a i j := by linarith only [ha i j]
      rw [hji, neg_mul]
  linarith only [he]

/-- The generator commutes with actual left-invariant differentiation in an
orthonormal frame. The two third-order terms cancel by skew adjointness. -/
theorem suLaplace_commutes_derive (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    (X : S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) (A : M) :
    suLaplace b (suDerive X f) A = suDerive X (suLaplace b f) A := by
  let a (i j : ι) := b.repr (specialUnitaryAd X (b i)) j
  let H (i j : ι) := suDerive (b i) (suDerive (b j) f) A
  have hcomm (i : ι) : suDerive X (suDerive (b i) f) =
      fun B => suDerive (b i) (suDerive X f) B + suDerive (specialUnitaryAd X (b i)) f B := by
    funext B
    linarith only [suDerive_commutator X (b i) hf B]
  have h₁ (i : ι) : suDerive (specialUnitaryAd X (b i)) (suDerive (b i) f) A =
      ∑ j, a i j * H j i := suDerive_basis b _ _ _
  have h₂ (i : ι) : suDerive (b i) (suDerive (specialUnitaryAd X (b i)) f) A =
      ∑ j, a i j * H i j := by
    have hfun : suDerive (specialUnitaryAd X (b i)) f = fun B => ∑ j, a i j * suDerive (b j) f B :=
      funext fun B => suDerive_basis b _ _ B
    rw [hfun, suDerive_finsetSum _ univ
      (fun j _ => (smooth_diff (suDerive_contDiff (b j) hf)).const_mul _) A]
    apply sum_congr rfl
    intro j _
    exact suDerive_const_mul_fun (b i) (a i j) (smooth_diff (suDerive_contDiff (b j) hf)) A
  have hterm (i : ι) :
      suDerive X (suDerive (b i) (suDerive (b i) f)) A -
        suDerive (b i) (suDerive (b i) (suDerive X f)) A = ∑ j, a i j * (H j i + H i j) := by
    have h := suDerive_commutator X (b i) (suDerive_contDiff (b i) hf) A
    rw [hcomm i, suDerive_add_fun _ (smooth_diff (suDerive_contDiff (b i) (suDerive_contDiff X hf)))
      (smooth_diff (suDerive_contDiff (specialUnitaryAd X (b i)) hf)) A, h₁, h₂] at h
    simp only [mul_add, sum_add_distrib]
    linarith only [h]
  symm
  apply sub_eq_zero.mp
  unfold suLaplace
  rw [suDerive_finsetSum _ univ (fun i _ => smooth_diff (suDerive_contDiff (b i) (suDerive_contDiff (b i) hf))) A,
    ← sum_sub_distrib]
  simp_rw [hterm]
  exact skew_symm_sum_eq_zero a (fun i j => H j i + H i j)
    (suFrame_ad_skew b hb X) (fun i j => add_comm _ _)

private theorem suLaplace_finset_sum (E : ι → S) {κ : Type*} (s : Finset κ)
    {f : κ → M → ℝ} (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) (A : M) :
    suLaplace E (fun B => ∑ j ∈ s, f j B) A = ∑ j ∈ s, suLaplace E (f j) A := by
  unfold suLaplace
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  have h : suDerive (E i) (fun B => ∑ j ∈ s, f j B) =
      fun B => ∑ j ∈ s, suDerive (E i) (f j) B :=
    funext fun B => suDerive_finsetSum _ s (fun j hj => smooth_diff (hf j hj)) B
  rw [h, suDerive_finsetSum _ s (fun j hj => smooth_diff (suDerive_contDiff _ (hf j hj))) A]

private theorem suLaplace_square (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) (A : M) :
    suLaplace E (fun B => (f B)^2) A =
      2 * f A * suLaplace E f A + 2 * suEnergy E f f A := by
  have hd : deriv (fun r : ℝ => r ^ 2) = fun r => 2 * r := by
    funext r
    rw [deriv_pow_field]
    norm_num
  have hd' (r : ℝ) : deriv (fun z : ℝ => 2 * z) r = 2 := by
    simpa only [mul_one] using ((hasDerivAt_id r).const_mul (2 : ℝ)).deriv
  have hs : ContDiff ℝ ∞ (fun r : ℝ => r^2) := contDiff_id.pow 2
  change suLaplace E ((fun r : ℝ => r^2) ∘ f) A = _
  rw [suLaplace_chain E hf hs A, hd, hd']

/-- The iterated carré du champ for the checked special-unitary generator. -/
def suGamma₂ (E : ι → S) (f : M → ℝ) (A : M) : ℝ :=
  (suLaplace E (suEnergy E f f) A - 2 * suEnergy E f (suLaplace E f) A) / 2

/-- In the bi-invariant frame the iterated energy is exactly the sum of
all squared second directional derivatives, including the mixed ones. -/
theorem suGamma₂_eq_sum_square (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    {f : M → ℝ} (hf : ContDiff ℝ ∞ f) (A : M) :
    suGamma₂ b f A = ∑ i, ∑ j, (suDerive (b i) (suDerive (b j) f) A)^2 := by
  have he : suEnergy b f f = fun B => ∑ j, (suDerive (b j) f B)^2 := by
    funext B
    simp only [suEnergy, pow_two]
  unfold suGamma₂
  rw [he, suLaplace_finset_sum _ _ (fun i _ => (suDerive_contDiff (b i) hf).pow _)]
  simp_rw [suLaplace_square _ (suDerive_contDiff _ hf), sum_add_distrib]
  have hfirst : (∑ i, 2 * suDerive (b i) f A * suLaplace b (suDerive (b i) f) A) =
      2 * suEnergy b f (suLaplace b f) A := by
    unfold suEnergy
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [suLaplace_commutes_derive b hb (b i) hf A, mul_assoc]
  rw [hfirst, ← Finset.mul_sum]
  have henergy : (∑ i, suEnergy b (suDerive (b i) f) (suDerive (b i) f) A) =
      ∑ i, ∑ j, (suDerive (b i) (suDerive (b j) f) A)^2 := by
    simp only [suEnergy, ←pow_two]
    exact Finset.sum_comm
  rw [henergy]
  ring

/-- The actual special-unitary diffusion satisfies the pointwise
Bakry–Émery curvature bound with the exact coefficient `card J / 2`. -/
theorem suGamma₂_ge_ricci (b : Module.Basis ι ℝ S) (hb : SUFrameIsOrthonormal b)
    {f : M → ℝ} (hf : ContDiff ℝ ∞ f) (A : M) :
    ((Fintype.card J : ℝ)/2) * suEnergy b f f A ≤ suGamma₂ b f A := by
  let H (i j : ι) := suDerive (b i) (suDerive (b j) f) A
  have hcurv := suFrame_bracket_square_sum b hb (suDeriveLinear f A)
  change (∑ i, ∑ j, suDerive (specialUnitaryAd (b i) (b j)) f A ^ 2) / 4 =
    ((Fintype.card J : ℝ)/2) * ∑ i, (suDerive (b i) f A)^2 at hcurv
  simp_rw [← suDerive_commutator _ _ hf A] at hcurv
  have hh : (∑ i, ∑ j, (H i j - H j i)^2) ≤ 4 * ∑ i, ∑ j, (H i j)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, (2 * (H i j)^2 + 2 * (H j i)^2) := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        nlinarith only [sq_nonneg (H i j + H j i)]
      _ = _ := by
        simp_rw [sum_add_distrib, ← Finset.mul_sum]
        rw [show (∑ i, ∑ j, H j i ^ 2) = ∑ i, ∑ j, H i j ^ 2 from Finset.sum_comm]
        ring
  rw [suGamma₂_eq_sum_square b hb hf A]
  change ((Fintype.card J : ℝ)/2) * (∑ i, suDerive (b i) f A * suDerive (b i) f A) ≤
    ∑ i, ∑ j, (H i j)^2
  simp only [←pow_two]
  rw [← hcurv]
  linarith only [hh]

#print axioms suLaplace_commutes_derive
#print axioms suGamma₂_eq_sum_square
#print axioms suGamma₂_ge_ricci

end
end SeparableVolume
