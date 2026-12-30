import NT.DynamicalSystems.Synchronization.Pulses
import Mathlib.Topology.MetricSpace.Contracting

namespace Mirollo

noncomputable section

def J (u : ℝ) : Prop := (2999:ℝ)/1000 ≤ u ∧ u ≤ (3001:ℝ)/1000
def hubClock (u : ℝ) : ℝ := α-4*β*u
def aClock (u : ℝ) : ℝ := α-β*hubClock u
def bAfterHub (u : ℝ) : ℝ := α*u-β*hubClock u
def bAfterReturn (u : ℝ) : ℝ := bAfterHub u-β*aClock u
def nextParameter (u : ℝ) : ℝ := bAfterReturn u / aClock u

structure Windows (u : ℝ) : Prop where
  first_pos : 1<u
  first_before_a : u<α
  clique_capture : (3001:ℝ)/1000 < u+β*u
  hub_later : u<hubClock u
  hub_beats_a : hubClock u<α
  hub_beats_b : hubClock u<α*u
  a_later : hubClock u<aClock u
  b_later : hubClock u<bAfterHub u
  a_beats_hub : aClock u<α*hubClock u
  a_beats_b : aClock u<bAfterHub u
  eight_not_enough : (1+8*β)*aClock u<α*hubClock u
  ninth_enough : α*hubClock u<(1+9*β)*aClock u
  b_not_recruited : aClock u<bAfterReturn u
  return_lower : (899:ℝ)/100<aClock u

/-- The strict timer inequalities have rational coefficients; their
truth is uniform on the entire closed return interval. -/
theorem windows {u : ℝ} (hu : J u) : Windows u := by
  obtain ⟨hl,hr⟩ := hu
  constructor
  all_goals
    try simp only [bAfterReturn,bAfterHub,aClock,hubClock,α,β]
    linarith only [hl,hr]

theorem aClock_pos {u : ℝ} (hu : J u) : 0<aClock u :=
  (by norm_num : (0:ℝ)<899/100).trans (windows hu).return_lower

theorem parameter_delta {u : ℝ} (hu : J u) :
    nextParameter u-3 = ((1989:ℝ)/250)*(u-3)/aClock u := by
  have h := (aClock_pos hu).ne'
  unfold nextParameter
  field_simp [h]
  unfold bAfterReturn bAfterHub aClock hubClock α β
  ring

theorem parameter_fixed : nextParameter 3=3 := by
  norm_num [nextParameter,bAfterReturn,bAfterHub,aClock,hubClock,α,β]

theorem parameter_contract {u : ℝ} (hu : J u) :
    |nextParameter u-3|≤(9:ℝ)/10*|u-3| := by
  rw [parameter_delta hu, abs_div,abs_mul,abs_of_pos (show (0:ℝ)<1989/250 by norm_num),
    abs_of_pos (aClock_pos hu)]
  apply (div_le_iff₀ (aClock_pos hu)).2
  have h : (1989:ℝ)/250 ≤ (9:ℝ)/10*aClock u := by linarith only [(windows hu).return_lower]
  have hm := mul_le_mul_of_nonneg_right h (abs_nonneg (u-3))
  simpa [mul_assoc,mul_comm,mul_left_comm] using hm

theorem parameter_inside {u : ℝ} (hu : J u) :
    (2999:ℝ)/1000<nextParameter u ∧ nextParameter u<(3001:ℝ)/1000 := by
  obtain ⟨hl,hr⟩ := hu
  have hU : |u-3|≤(1:ℝ)/1000 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hc := (parameter_contract (show J u from ⟨hl,hr⟩)).trans
    (mul_le_mul_of_nonneg_left hU (by norm_num))
  have hs := abs_le.mp hc
  exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩

theorem parameter_invariant {u : ℝ} (hu : J u) : J (nextParameter u) :=
  ⟨(parameter_inside hu).1.le,(parameter_inside hu).2.le⟩

theorem parameter_iterate_J {u : ℝ} (hu : J u) (n : ℕ) :
    J (nextParameter^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact parameter_invariant ih

theorem parameter_geometric_bound {u : ℝ} (hu : J u) (n : ℕ) :
    |(nextParameter^[n] u)-3| ≤ ((9:ℝ)/10)^n*|u-3| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      |nextParameter (nextParameter^[n] u)-3| ≤ (9:ℝ)/10*|(nextParameter^[n] u)-3| :=
        parameter_contract (parameter_iterate_J hu n)
      _ ≤ _ := by
        rw [pow_succ']
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤9/10)

theorem clocks_at_fixed_point :
    hubClock 3=9/2 ∧ aClock 3=9 ∧ bAfterReturn 3=27 := by
  norm_num [hubClock,aClock,bAfterHub,bAfterReturn,α,β]

#print axioms windows
#print axioms parameter_geometric_bound

end
end Mirollo
