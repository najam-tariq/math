import NT.QuantumInformation.BellInjection.EntropySpectrum

open Finset Matrix
open scoped Classical BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

lemma logWeight_le_sqrt {x : ℝ} (hx : 0≤x) (hx₁ : x≤1) :
    x*(Real.log x+1)^2 ≤ 16*Real.sqrt x := by
  by_cases h : x=0
  · simp [h]
  have hx' : 0<x := hx.lt_of_ne (Ne.symm h)
  let y := -Real.log x
  have hy : 0≤y := neg_nonneg.mpr (Real.log_nonpos hx hx₁)
  have hlog : Real.log x = -y := by simp [y]
  have hspec : (1+y)^2 ≤ 16*Real.exp (y/2) := by
    have hstep : ((1+y)/4)^2 ≤ Real.exp (y/4)^2 := by
      apply (sq_le_sq₀ (by positivity) (Real.exp_nonneg _)).mpr
      linarith only [Real.add_one_le_exp (y/4)]
    rw [pow_two (Real.exp (y/4)),← Real.exp_add,show y/4+y/4=y/2 by ring] at hstep
    nlinarith only [hstep]
  have hsqrt : Real.exp (-(y/2)) = Real.sqrt x := by
    apply (sq_eq_sq₀ (Real.exp_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hx,pow_two,← Real.exp_add,show -(y/2)+-(y/2)=Real.log x by linarith only [hlog],
      Real.exp_log hx']
  have hprod : x*Real.exp (y/2) = Real.sqrt x := by
    calc
      _ = Real.exp (-y)*Real.exp (y/2) := by rw [← hlog,Real.exp_log hx']
      _ = Real.exp (-(y/2)) := by rw [← Real.exp_add]; congr 1; ring
      _ = _ := hsqrt
  calc
    _ ≤ x*(1+y)^2 := by
      apply mul_le_mul_of_nonneg_left _ hx
      rw [hlog]
      nlinarith only [hy]
    _ ≤ x*(16*Real.exp (y/2)) := mul_le_mul_of_nonneg_left hspec hx
    _ = _ := by rw [← mul_left_comm,hprod]

/-- The eigenvalue log moment entering the entropy gradient estimate.
A threshold at 1/N² bounds each small term by 16/N, while the other terms
retain their probability weights. The estimate includes zero weights. -/
theorem probability_entropy_log_moment {A : Type*} [Fintype A] [Nonempty A] {p : A → ℝ}
    (hp : ∀ i,0≤p i) (h₁ : (∑ i,p i)≤1) :
    (∑ i,p i*(Real.log (p i)+1)^2) ≤ (1+2*Real.log (Fintype.card A:ℝ))^2+16 := by
  let N : ℝ := Fintype.card A
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have hN₁ : 1≤N := by
    unfold N
    exact_mod_cast (show 1≤Fintype.card A from Fintype.card_pos)
  have hlN : 0≤Real.log N := Real.log_nonneg hN₁
  have hpoint (i : A) :
      p i*(Real.log (p i)+1)^2 ≤ p i*(1+2*Real.log N)^2+16/N := by
    have hpi : p i≤1 := (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans h₁
    by_cases hi : (N^2)⁻¹≤p i
    · have hm := Real.log_le_log (inv_pos.mpr (sq_pos_of_pos hN)) hi
      rw [Real.log_inv,Real.log_pow] at hm
      norm_num at hm
      have ht := Real.log_nonpos (hp i) hpi
      have hab : |Real.log (p i)+1| ≤ 1+2*Real.log N := by
        rw [abs_le]
        constructor <;> linarith
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by linarith : 0≤1+2*Real.log N)).mpr hab
      rw [sq_abs] at hsq
      exact (mul_le_mul_of_nonneg_left hsq (hp i)).trans (le_add_of_nonneg_right (by positivity))
    · have hi' : Real.sqrt (p i) ≤ N⁻¹ := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.mpr hN.le)).mp
        rw [Real.sq_sqrt (hp i),inv_pow]
        exact le_of_lt (lt_of_not_ge hi)
      have h := (logWeight_le_sqrt (hp i) hpi).trans (mul_le_mul_of_nonneg_left hi' (by norm_num))
      rw [← div_eq_mul_inv] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg (hp i) (sq_nonneg _)))
  calc
    _ ≤ ∑ i,(p i*(1+2*Real.log N)^2+16/N) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change (∑ i,p i)*(1+2*Real.log N)^2+N*(16/N) ≤ _
      have h : N*(16/N)=16 := by field_simp
      rw [h]
      simpa only [one_mul] using add_le_add_left
        (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1+2*Real.log N))) 16

theorem density_entropy_log_moment {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {M : Matrix A A ℂ} (hM : M.PosSemidef) (ht : M.trace=1) :
    (∑ i,hM.isHermitian.eigenvalues i*(Real.log (hM.isHermitian.eigenvalues i)+1)^2) ≤
      (1+2*Real.log (Fintype.card A:ℝ))^2+16 :=
  probability_entropy_log_moment hM.eigenvalues_nonneg (sum_eigenvalues_eq_one hM.isHermitian ht).le

#print axioms density_entropy_log_moment

end
end FastScramblers
