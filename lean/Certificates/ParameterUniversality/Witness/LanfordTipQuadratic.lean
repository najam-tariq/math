import Witness.LanfordTipPrimitive

namespace FeigenbaumTangency
open Set Function
noncomputable section

private theorem old_smooth_nat_le (n : ℕ) : (n:WithTop ℕ∞) ≤ shapeSmoothOrder :=
  WithTop.coe_le_coe.mpr le_top

theorem real_even_jet_at_neg {f : ℝ→ℝ} (he : Function.Even f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n f (-x)=(-1:ℝ)^n*iteratedDeriv n f x := by
  simpa only [show (fun y => f (-y))=f from funext he,neg_neg,smul_eq_mul]
    using iteratedDeriv_comp_neg n f (-x)

theorem real_even_jet_at_tip_zero {f : ℝ→ℝ} (he : Function.Even f) {n : ℕ}
    (hn : Odd n) : iteratedDeriv n f 0=0 := by
  have h := real_even_jet_at_neg he n 0
  rw [neg_zero,hn.neg_one_pow,neg_one_mul] at h
  linarith

def realTipQuadratic (c : ℝ) (x : ℝ) : ℝ := (c/2)*x^2

theorem realTipQuadratic_smooth (c : ℝ) : ContDiff ℝ shapeSmoothOrder (realTipQuadratic c) :=
  contDiff_const.mul (contDiff_id.pow 2)

theorem realTipQuadratic_deriv (c : ℝ) : deriv (realTipQuadratic c)=fun x => c*x := by
  funext x
  have h := ((hasDerivAt_id x).pow 2).const_mul (c/2)
  have h' : HasDerivAt (realTipQuadratic c) (c*x) x := by
    convert h using 1
    simp only [id_eq,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one]
    ring
  exact h'.deriv

theorem realTipQuadratic_second (c : ℝ) : iteratedDeriv 2 (realTipQuadratic c)=fun _ => c := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ',iteratedDeriv_one,realTipQuadratic_deriv]
  funext x
  have h := ((hasDerivAt_id x).const_mul c).deriv
  simpa only [id_eq,mul_one] using h

theorem realTipQuadratic_third (c : ℝ) : iteratedDeriv 3 (realTipQuadratic c)=0 := by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,realTipQuadratic_second]
  funext x
  exact deriv_const x c

theorem realTipQuadratic_fourth (c : ℝ) : iteratedDeriv 4 (realTipQuadratic c)=0 := by
  rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,realTipQuadratic_third]
  funext x
  exact deriv_const x 0

theorem realTipQuadratic_jet_bound {c E : ℝ} (hE : 0≤E) (hc : |c|≤E) :
    FiniteJetBound 4 (realTipQuadratic c) (Icc (-1:ℝ) 1) E := by
  intro j hj x hx
  have hax : |x|≤1 := abs_le.mpr hx
  have hx2 : |x|^2≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hax 2
  have jcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases jcases with rfl | rfl | rfl | rfl | rfl
  · rw [iteratedDeriv_zero,realTipQuadratic,abs_mul,abs_div,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have hd : (0:ℝ)≤|c|/2 := div_nonneg (abs_nonneg _) (by norm_num)
    have h := mul_le_of_le_one_right hd hx2
    exact h.trans ((div_le_self (abs_nonneg c) (by norm_num)).trans hc)
  · rw [iteratedDeriv_one,realTipQuadratic_deriv,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hax).trans hc
  · rw [realTipQuadratic_second]
    exact hc
  · rw [realTipQuadratic_third,Pi.zero_apply,abs_zero]
    exact hE
  · rw [realTipQuadratic_fourth,Pi.zero_apply,abs_zero]
    exact hE

/-- An even normalized variation has only one lower tip
coefficient. Subtracting that quadratic leaves exactly the
fourfold primitive of its fourth derivative. -/
theorem real_normalized_even_flat_decomposition {f : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder f) (he : Function.Even f) (h0 : f 0=0) :
    f=realFlatPrimitive 4 (iteratedDeriv 4 f)+realTipQuadratic (iteratedDeriv 2 f 0) := by
  let Q := realTipQuadratic (iteratedDeriv 2 f 0)
  have hQ := realTipQuadratic_smooth (iteratedDeriv 2 f 0)
  let g := f-Q
  have hg : ContDiff ℝ shapeSmoothOrder g := hF.sub hQ
  have hSub (j : ℕ) (x : ℝ) : iteratedDeriv j g x=iteratedDeriv j f x-iteratedDeriv j Q x :=
    iteratedDeriv_sub (hF.of_le (old_smooth_nat_le j)).contDiffAt (hQ.of_le (old_smooth_nat_le j)).contDiffAt
  have hTip (j : ℕ) (hj : j<4) : iteratedDeriv j g 0=0 := by
    rw [hSub]
    have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hs with rfl | rfl | rfl | rfl
    · rw [iteratedDeriv_zero,h0]
      simp [Q,realTipQuadratic]
    · rw [real_even_jet_at_tip_zero he (by decide : Odd 1),iteratedDeriv_one]
      simp [Q,realTipQuadratic_deriv]
    · rw [show Q=realTipQuadratic (iteratedDeriv 2 f 0) from rfl,realTipQuadratic_second,sub_self]
    · rw [real_even_jet_at_tip_zero he (by decide : Odd 3)]
      simp [Q,realTipQuadratic_third]
  have hD : iteratedDeriv 4 g=iteratedDeriv 4 f := by
    funext x
    rw [hSub,show Q=realTipQuadratic (iteratedDeriv 2 f 0) from rfl,realTipQuadratic_fourth,
      Pi.zero_apply,sub_zero]
  have h := realFlatPrimitive_recovers hg 4 hTip
  rw [hD] at h
  rw [←show Q=realTipQuadratic (iteratedDeriv 2 f 0) from rfl,h]
  change f=f-Q+Q
  abel

#print axioms real_normalized_even_flat_decomposition
#print axioms realTipQuadratic_jet_bound

end
end FeigenbaumTangency
