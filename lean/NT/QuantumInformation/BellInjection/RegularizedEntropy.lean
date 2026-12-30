import NT.QuantumInformation.BellInjection.EntropyLogMoment

open Finset Matrix
open scoped Classical BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

def entropyReg (ε x : ℝ) : ℝ := -x*Real.log (x+ε)
def entropyRegSlope (ε x : ℝ) : ℝ := -Real.log (x+ε)-x/(x+ε)

/-- Scalar supporting line on the whole nonnegative axis. The logarithm
bound gives a nonpositive remainder without any invertibility of x. -/
theorem entropyReg_tangent {ε x y : ℝ} (hε : 0<ε) (hx : 0≤x) (hy : 0≤y) :
    entropyReg ε y-entropyReg ε x ≤ entropyRegSlope ε x*(y-x) := by
  have hX : 0<x+ε := by linarith
  have hY : 0<y+ε := by linarith
  have hb := Real.one_sub_inv_le_log_of_pos (div_pos hY hX)
  rw [inv_div,Real.log_div hY.ne' hX.ne'] at hb
  have hratio : 1-(x+ε)/(y+ε)=(y-x)/(y+ε) := by
    field_simp [hY.ne']
    <;> ring
  rw [hratio] at hb
  have hcross :
      x/(x+ε)*(y-x)-y*((y-x)/(y+ε)) = -ε*(y-x)^2/((x+ε)*(y+ε)) := by
    field_simp [hX.ne',hY.ne']
    <;> ring
  have hneg : -ε*(y-x)^2/((x+ε)*(y+ε))≤0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (sq_nonneg _))
      (mul_nonneg hX.le hY.le)
  have hc := hcross.le.trans hneg
  have hb' := mul_le_mul_of_nonneg_left hb hy
  unfold entropyReg entropyRegSlope
  nlinarith only [hc,hb']

/-- Regularization lowers each scalar entropy value by no more than
ε, uniformly down to zero. -/
theorem entropyReg_approx {ε x : ℝ} (hε : 0<ε) (hx : 0≤x) :
    0≤Real.negMulLog x-entropyReg ε x ∧ Real.negMulLog x-entropyReg ε x≤ε := by
  by_cases h : x=0
  · simp [h,entropyReg,hε.le]
  have hx' : 0<x := hx.lt_of_ne (Ne.symm h)
  have hY : 0<x+ε := by linarith
  have h₁ : 1≤(x+ε)/x := (le_div_iff₀ hx').mpr (by linarith)
  have hl := Real.log_nonneg h₁
  have hb := Real.log_le_sub_one_of_pos (div_pos hY hx')
  rw [Real.log_div hY.ne' h] at hl hb
  have hh : x*((x+ε)/x-1)=ε := by field_simp; ring
  have hmul := (mul_le_mul_of_nonneg_left hb hx).trans_eq hh
  unfold Real.negMulLog entropyReg
  constructor
  · nlinarith only [mul_nonneg hx hl]
  · nlinarith only [hmul]

lemma entropyRegSlope_range {ε x : ℝ} (hε : 0<ε) (hε₁ : ε≤1) (hx : 0≤x) (hx₁ : x≤1) :
    -2 ≤ entropyRegSlope ε x ∧ entropyRegSlope ε x ≤ -Real.log ε := by
  have hX : 0<x+ε := by linarith
  have h₂ : x+ε≤2 := by linarith
  have ht := (Real.log_le_log hX h₂).trans
    (show Real.log 2≤1 by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      norm_num at h
      exact h)
  have hq : x/(x+ε)≤1 := (div_le_one hX).mpr (by linarith)
  have hm := Real.log_le_log hε (show ε≤x+ε by linarith)
  have hn := div_nonneg hx hX.le
  unfold entropyRegSlope
  constructor <;> linarith

lemma entropyRegSlope_abs_bound {ε x : ℝ} (hε : 0<ε) (hε₁ : ε≤1) (hx : 0≤x) (hx₁ : x≤1) :
    |entropyRegSlope ε x| ≤ 2+|Real.log ε| := by
  have h := entropyRegSlope_range hε hε₁ hx hx₁
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (Real.log ε),neg_le_abs (Real.log ε)]

lemma entropyRegSlope_sq_bound {ε x : ℝ} (hε : 0<ε) (hε₁ : ε≤1) (hx : 0<x) (hx₁ : x≤1) :
    (entropyRegSlope ε x)^2 ≤ 2*(Real.log x+1)^2+18 := by
  have hm := Real.log_le_log hx (show x≤x+ε by linarith)
  have hq := div_nonneg hx.le (show 0≤x+ε by positivity)
  have hr := (entropyRegSlope_range hε hε₁ hx.le hx₁).1
  have ht : entropyRegSlope ε x≤ -Real.log x := by unfold entropyRegSlope; linarith
  have hab : |entropyRegSlope ε x| ≤ |Real.log x+1|+3 := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log x+1),neg_le_abs (Real.log x+1)]
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤|Real.log x+1|+3)).mpr hab
  rw [sq_abs] at hsq
  have h₂ : (|Real.log x+1|+3)^2 ≤ 2*(Real.log x+1)^2+18 := by
    nlinarith only [sq_nonneg (|Real.log x+1|-3),sq_abs (Real.log x+1)]
  exact hsq.trans h₂

/-- A dimension-logarithmic weighted bound on the slope, uniform in
the positive regularization parameter. Zero spectral mass contributes
zero before this bound is taken. -/
theorem entropyReg_slope_moment {A : Type*} [Fintype A] [Nonempty A] {p : A → ℝ}
    (hp : ∀ i,0≤p i) (h₁ : (∑ i,p i)≤1) {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    (∑ i,p i*(entropyRegSlope ε (p i))^2) ≤ (10*(1+Real.log (Fintype.card A:ℝ)))^2 := by
  let L := Real.log (Fintype.card A:ℝ)
  have hN : 1≤(Fintype.card A:ℝ) := by
    exact_mod_cast (show 1≤Fintype.card A from Fintype.card_pos)
  have hL : 0≤L := Real.log_nonneg hN
  have ht := probability_entropy_log_moment hp h₁
  have hs : (∑ i,p i*(entropyRegSlope ε (p i))^2) ≤
      ∑ i,p i*(2*(Real.log (p i)+1)^2+18) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : p i=0
    · simp [h]
    exact mul_le_mul_of_nonneg_left
      (entropyRegSlope_sq_bound hε hε₁ ((hp i).lt_of_ne (Ne.symm h))
        ((Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans h₁)) (hp i)
  calc
    _ ≤ _ := hs
    _ = 2*(∑ i,p i*(Real.log (p i)+1)^2)+18*(∑ i,p i) := by
      simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun _ _ => by ring)
      · exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ 2*((1+2*L)^2+16)+18 := by
      have ha := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)
      have hb := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤18)
      change 2*(∑ i,p i*(Real.log (p i)+1)^2)≤2*((1+2*L)^2+16) at ha
      linarith
    _ ≤ _ := by change _ ≤ (10*(1+L))^2; nlinarith only [hL,sq_nonneg L]

#print axioms entropyReg_tangent
#print axioms entropyReg_approx
#print axioms entropyReg_slope_moment

end
end FastScramblers
