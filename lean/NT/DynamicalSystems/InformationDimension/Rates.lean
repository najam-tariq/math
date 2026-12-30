import Mathlib

open Set Filter Asymptotics
open scoped Topology BigOperators

namespace FOY
noncomputable section

structure Params where
  p : ℝ
  a₀ : ℝ
  a₁ : ℝ
  p_pos : 0<p
  p_lt_one : p<1
  a₀_pos : 0<a₀
  a₁_pos : 0<a₁

namespace Params

def b₀ (P : Params) := -Real.log (1-P.p)
def b₁ (P : Params) := -Real.log P.p
def d (P : Params) := P.a₁-P.a₀
def e (P : Params) := P.b₁-P.b₀
def a (P : Params) (q : ℝ) := P.a₀+P.d*q
def b (P : Params) (q : ℝ) := P.b₀+P.e*q
abbrev A (P : Params) := P.a P.p
abbrev B (P : Params) := P.b P.p
def v (P : Params) := P.p*(1-P.p)
def h (P : Params) := P.B/P.A
def K (P : Params) := P.e-P.h*P.d
def varianceRate (P : Params) := P.v*P.K^2/P.A
def drift (P : Params) (q : ℝ) := P.b q/P.a q
def cubic (P : Params) := (2*P.p-1)/(6*P.v^2*P.A)+P.d/(2*P.v*P.A^2)

theorem a_mix (P : Params) (q : ℝ) : P.a q = (1-q)*P.a₀ + q*P.a₁ := by
  simp only [a,d]
  ring

theorem a_pos (P : Params) {q : ℝ} (h₀ : 0≤q) (h₁ : q≤1) : 0<P.a q := by
  rw [P.a_mix]
  by_cases hq : q=0
  · simpa [hq] using P.a₀_pos
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) P.a₀_pos.le)
      (mul_pos (lt_of_le_of_ne h₀ (Ne.symm hq)) P.a₁_pos)

theorem A_pos (P : Params) : 0<P.A := P.a_pos P.p_pos.le P.p_lt_one.le
theorem v_pos (P : Params) : 0<P.v := mul_pos P.p_pos (sub_pos.mpr P.p_lt_one)

theorem varianceRate_pos (P : Params) (hK : P.K≠0) : 0<P.varianceRate :=
  div_pos (mul_pos P.v_pos (sq_pos_of_ne_zero hK)) P.A_pos

theorem a_shift (P : Params) (x : ℝ) : P.a (P.p+x)=P.A+P.d*x := by
  simp only [a]
  ring

theorem b_shift (P : Params) (x : ℝ) : P.b (P.p+x)=P.B+P.e*x := by
  simp only [b]
  ring

theorem drift_shift (P : Params) (x : ℝ) (ha : P.A+P.d*x≠0) :
    P.drift (P.p+x)-P.h = P.K*x/(P.A+P.d*x) := by
  rw [drift,a_shift,b_shift]
  apply (eq_div_iff ha).mpr
  rw [sub_mul,div_mul_cancel₀ _ ha,K,h]
  field_simp [P.A_pos.ne']
  ring

theorem gaussRate_eq (P : Params) (hK : P.K≠0) (x : ℝ) (ha : P.A+P.d*x≠0) :
    (P.drift (P.p+x)-P.h)^2/(2*P.varianceRate) =
      P.A*x^2/(2*P.v*(P.A+P.d*x)^2) := by
  rw [drift_shift _ _ ha,varianceRate]
  field_simp [ha,P.A_pos.ne',P.v_pos.ne',hK]

theorem K_cross (P : Params) : P.A*P.K = P.a₀*(P.b₁-P.b₀)-P.b₀*P.d := by
  rw [K,h,e]
  field_simp [P.A_pos.ne']
  simp only [a,b,e]
  ring

theorem cubic_cross (P : Params) :
    (6*P.v^2*P.A^2)*P.cubic = (2*P.p-1)*P.a₀+P.p*(2-P.p)*P.d := by
  unfold cubic
  field_simp [P.A_pos.ne',P.v_pos.ne']
  simp only [a,v]
  ring

end Params

def KL (p q : ℝ) :=
  q * (Real.log q-Real.log p) + (1-q)*(Real.log (1-q)-Real.log (1-p))

def kl₁ (p q : ℝ) := Real.log q - Real.log p - (Real.log (1-q)-Real.log (1-p))
def kl₂ (q : ℝ) := q⁻¹+(1-q)⁻¹
def kl₃ (q : ℝ) := -(q^2)⁻¹+((1-q)^2)⁻¹

theorem KL_zero (p : ℝ) : KL p p=0 := by simp [KL]
theorem kl₁_zero (p : ℝ) : kl₁ p p=0 := by simp [kl₁]

theorem KL_as_ratio {p q : ℝ} (hp : 0<p) (hq : 0<q) (hp' : p<1) (hq' : q<1) :
    KL p q=q*Real.log (q/p)+(1-q)*Real.log ((1-q)/(1-p)) := by
  rw [Real.log_div hq.ne' hp.ne', Real.log_div (sub_pos.mpr hq').ne' (sub_pos.mpr hp').ne']
  rfl

theorem KL_hasDeriv (p : ℝ) {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    HasDerivAt (KL p) (kl₁ p q) q := by
  have h₁ := (Real.hasDerivAt_log hq.1.ne').sub_const (Real.log p)
  have ht := (hasDerivAt_id q).const_sub 1
  have h₂ := (ht.log (sub_pos.mpr hq.2).ne').sub_const (Real.log (1-p))
  convert ((hasDerivAt_id q).mul h₁).add (ht.mul h₂) using 1
  unfold kl₁
  simp only [id_eq,one_mul,neg_mul]
  field_simp [hq.1.ne',(sub_pos.mpr hq.2).ne']
  ring

theorem kl₁_hasDeriv (p : ℝ) {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    HasDerivAt (kl₁ p) (kl₂ q) q := by
  have h₁ := (Real.hasDerivAt_log hq.1.ne').sub_const (Real.log p)
  have h₂ := (((hasDerivAt_id q).const_sub 1).log (sub_pos.mpr hq.2).ne').sub_const (Real.log (1-p))
  convert h₁.sub h₂ using 1
  simp [kl₂,div_eq_mul_inv]

theorem kl₂_hasDeriv {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) : HasDerivAt kl₂ (kl₃ q) q := by
  have h₁ := (hasDerivAt_id q).inv hq.1.ne'
  have h₂ := ((hasDerivAt_id q).const_sub 1).inv (sub_pos.mpr hq.2).ne'
  convert h₁.add h₂ using 1
  simp [kl₃,id_eq,div_eq_mul_inv]

theorem iter₂_KL (p : ℝ) {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) : iteratedDeriv 2 (KL p) q=kl₂ q := by
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  have he : deriv (KL p) =ᶠ[𝓝 q] kl₁ p :=
    Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2) (fun _ h => (KL_hasDeriv p h).deriv)
  rw [he.deriv_eq,(kl₁_hasDeriv p hq).deriv]

theorem iter₃_KL (p : ℝ) {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) : iteratedDeriv 3 (KL p) q=kl₃ q := by
  rw [iteratedDeriv_succ]
  have he : iteratedDeriv 2 (KL p) =ᶠ[𝓝 q] kl₂ :=
    Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2) (fun _ h => iter₂_KL p h)
  rw [he.deriv_eq,(kl₂_hasDeriv hq).deriv]

theorem KL_smoothOn {n : ℕ} (p : ℝ) : ContDiffOn ℝ n (KL p) (Ioo (0:ℝ) 1) := by
  intro q hq
  have h₁ : ContDiffAt ℝ n Real.log q := Real.contDiffAt_log.mpr hq.1.ne'
  have hl : ContDiffAt ℝ n Real.log (1-q) := Real.contDiffAt_log.mpr (sub_pos.mpr hq.2).ne'
  have hq' : ContDiffAt ℝ n (fun q : ℝ => 1-q) q := contDiffAt_const.sub contDiffAt_id
  exact (((contDiffAt_id.mul (h₁.sub contDiffAt_const)).add
    (hq'.mul ((hl.comp q hq').sub contDiffAt_const))).contDiffWithinAt)

theorem KL_taylor (P : Params) :
    (fun q : ℝ => KL P.p q-((q-P.p)^2/(2*P.v)+(2*P.p-1)*(q-P.p)^3/(6*P.v^2)))
      =o[𝓝 P.p] fun q => (q-P.p)^3 := by
  let S := Ioo (0:ℝ) 1
  have hp : P.p∈S := ⟨P.p_pos,P.p_lt_one⟩
  have hn : S∈𝓝 P.p := Ioo_mem_nhds P.p_pos P.p_lt_one
  have hSm := KL_smoothOn (n:=3) P.p
  have ht := taylor_isLittleO (convex_Ioo (0:ℝ) 1) hp hSm
  rw [nhdsWithin_eq_nhds.mpr hn] at ht
  change (fun x => KL P.p x - taylorWithinEval (KL P.p) 3 S P.p x) =o[𝓝 P.p] _ at ht
  have hiter (k : ℕ) (_hk : k≤3) :
      iteratedDerivWithin k (KL P.p) S P.p=iteratedDeriv k (KL P.p) P.p :=
    iteratedDerivWithin_of_isOpen isOpen_Ioo hp
  have h2 : kl₂ P.p=1/P.v := by
    unfold kl₂ Params.v
    field_simp [P.p_pos.ne',(sub_pos.mpr P.p_lt_one).ne']
    ring
  have h3 : kl₃ P.p=(2*P.p-1)/P.v^2 := by
    unfold kl₃ Params.v
    field_simp [P.p_pos.ne',(sub_pos.mpr P.p_lt_one).ne']
    ring
  have poly (q : ℝ) : taylorWithinEval (KL P.p) 3 S P.p q =
      (q-P.p)^2/(2*P.v)+(2*P.p-1)*(q-P.p)^3/(6*P.v^2) := by
    rw [taylor_within_apply]
    simp only [show (3:ℕ)+1=4 by decide,Finset.sum_range_succ,Finset.sum_range_zero]
    rw [hiter 0 (by decide),hiter 1 (by decide),hiter 2 (by decide),hiter 3 (by decide)]
    rw [iteratedDeriv_zero,KL_zero,iteratedDeriv_one,(KL_hasDeriv P.p hp).deriv,kl₁_zero,
      iter₂_KL P.p hp,iter₃_KL P.p hp,h2,h3]
    simp only [Nat.factorial_zero,Nat.factorial_succ,
      Nat.mul_one,smul_eq_mul, mul_zero,zero_add]
    ring
  simpa only [poly] using ht

#print axioms KL_taylor

end
end FOY
