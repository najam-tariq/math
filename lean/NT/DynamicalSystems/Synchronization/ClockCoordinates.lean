import NT.DynamicalSystems.Synchronization.Pulses
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Mirollo

noncomputable section

def drift (s x : ℝ) : ℝ := inputI-(inputI-x)*Real.exp (-s)
def timer (q x : ℝ) : ℝ := q*(inputI-x)/(inputI-1)
def voltage (q t : ℝ) : ℝ := inputI-(inputI-1)*t/q

theorem leak_solves (x s : ℝ) :
    HasDerivAt (fun s => drift s x) (inputI-drift s x) s := by
  have he := ((hasDerivAt_id s).neg).exp
  have h := (hasDerivAt_const s inputI).sub (he.const_mul (inputI-x))
  convert h using 1
  simp [drift]

theorem drift_zero (x : ℝ) : drift 0 x=x := by
  simp [drift]

theorem timer_constant_on_free_flow (q x s : ℝ) :
    timer (q*Real.exp s) (drift s x)=timer q x := by
  unfold timer drift
  rw [sub_sub_cancel,Real.exp_neg]
  have h : Real.exp s≠0 := (Real.exp_pos s).ne'
  field_simp

theorem threshold_timer (q : ℝ) : timer q 1=q := by
  have h : inputI-1≠0 := by norm_num [inputI]
  unfold timer
  exact mul_div_cancel_right₀ _ h

theorem reset_timer (q : ℝ) : timer q 0=α*q := by
  rw [timer,sub_zero,α_const]
  ring

theorem pulse_timer (q x : ℝ) : timer q (x+pulse)=timer q x-β*q := by
  rw [β_const]
  unfold timer
  ring

theorem timer_hits_iff {q : ℝ} (hq : 0<q) (x : ℝ) :
    timer q x≤q ↔ 1≤x := by
  rw [timer,div_le_iff₀ (by norm_num [inputI] : 0 < inputI-1)]
  constructor
  · intro hh
    have h' := le_of_mul_le_mul_left (a:=q) hh hq
    linarith only [h']
  · intro hh
    apply mul_le_mul_of_nonneg_left _ hq.le
    linarith only [hh]

theorem voltage_inverse {q : ℝ} (hq : 0<q) (t : ℝ) :
    timer q (voltage q t)=t := by
  have hI : inputI-1≠0 := by norm_num [inputI]
  unfold timer voltage
  field_simp [hq.ne',hI]
  ring

def naturalPeriod : ℝ := Real.log α
def rise (φ : ℝ) : ℝ := drift (naturalPeriod*φ) 0

theorem rise_zero : rise 0=0 := by simp [rise,drift_zero]
theorem rise_one : rise 1=1 := by
  have ha : 0<α := by norm_num [α]
  unfold rise drift naturalPeriod
  rw [mul_one,Real.exp_neg,Real.exp_log ha]
  norm_num [inputI,α]

theorem rise_strictMono : StrictMono rise := by
  have hT : 0<naturalPeriod := Real.log_pos (by norm_num [α])
  have hI : 0 < inputI := by norm_num [inputI]
  intro x y hxy
  have hf : -(naturalPeriod*y)< -(naturalPeriod*x) := by nlinarith only [hxy,hT,mul_pos hT (sub_pos.mpr hxy)]
  have h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hf) hI
  unfold rise drift
  linarith only [h]

#print axioms leak_solves
#print axioms timer_constant_on_free_flow
#print axioms rise_strictMono

end
end Mirollo
