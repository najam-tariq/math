import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

def pathLength (k : ℕ) : ℕ := 3*k+2
def phase (k j : ℕ) : ℝ :=
  if j=0 ∨ pathLength k≤j then 0 else -(((j-1)%3:ℕ):ℝ)*(Real.pi/6)

def pathForce (k j : ℕ) : ℝ := Real.sin (phase k j-phase k (j+1))

def tripleForce (j : ℕ) : ℝ := if j%3=2 then -Real.sqrt 3/2 else 1/2

def deficit : ℝ := 1-Real.sqrt 3/2

theorem pathLength_pos (k : ℕ) : 0<pathLength k := by unfold pathLength; omega

theorem phase_zero (k : ℕ) : phase k 0=0 := by simp [phase]

theorem phase_end (k : ℕ) : phase k (pathLength k)=0 := by simp [phase]

theorem phase_before_end (k : ℕ) : phase k (pathLength k-1)=0 := by
  have h : (pathLength k-1-1)%3=0 := by unfold pathLength; omega
  simp [phase,h]

theorem phase_in_arc (k j : ℕ) : -Real.pi/3≤phase k j ∧ phase k j≤0 := by
  have hp := Real.pi_pos
  unfold phase
  split
  · exact ⟨by linarith,le_refl _⟩
  · have hi : (((j-1)%3:ℕ):ℝ) ≤ 2 := by
      exact_mod_cast (show (j-1)%3≤2 by omega)
    have he := mul_le_mul_of_nonneg_right hi (show (0:ℝ)≤Real.pi/6 by positivity)
    have hz := mul_nonneg (Nat.cast_nonneg ((j-1)%3)) (show (0:ℝ)≤Real.pi/6 by positivity)
    constructor <;> linarith only [he,hz]

theorem phase_inequality (k a b : ℕ) :
    |phase k a-phase k b|≤Real.pi/3 := by
  exact abs_le.mpr ⟨by linarith only [(phase_in_arc k a).1,(phase_in_arc k b).2],
    by linarith only [(phase_in_arc k a).2,(phase_in_arc k b).1]⟩

theorem pathForce_zero (k : ℕ) : pathForce k 0=0 := by
  simp [pathForce,phase,pathLength,show ¬(3*k+2≤1) by omega]

theorem pathForce_last (k : ℕ) : pathForce k (pathLength k-1)=0 := by
  have he : pathLength k-1+1=pathLength k := by have hp:=pathLength_pos k; omega
  simp [pathForce,he,phase_before_end,phase_end]

theorem pathForce_inside {k j : ℕ} (hj : 0<j) (hl : j+1<pathLength k) :
    pathForce k j=tripleForce (j-1) := by
  have h₁ : ¬(j=0 ∨ pathLength k≤j) := by omega
  have h₂ : ¬(j+1=0 ∨ pathLength k≤j+1) := by omega
  have h₃ : (j+1-1)%3=j%3 := by omega
  unfold pathForce phase tripleForce
  rw [if_neg h₁,if_neg h₂,h₃]
  rcases (show (j-1)%3=0 ∨ (j-1)%3=1 ∨ (j-1)%3=2 by omega) with hm|hm|hm
  · have he : j%3=1 := by omega
    simp [hm,he,Real.sin_pi_div_six]
  · have he : j%3=2 := by omega
    have ep : -((1:ℕ):ℝ)*(Real.pi/6)- -((2:ℕ):ℝ)*(Real.pi/6)=Real.pi/6 := by push_cast; ring
    simp only [hm,he,show (1:ℕ)≠2 by decide,if_false,ep,Real.sin_pi_div_six]
  · have he : j%3=0 := by omega
    simp only [hm,he,if_true,Nat.cast_ofNat,Nat.cast_zero,neg_zero,zero_mul,sub_zero]
    rw [show -(2:ℝ)*(Real.pi/6) = -(Real.pi/3) by ring,Real.sin_neg,Real.sin_pi_div_three]
    ring

theorem deficit_pos : 0<deficit := by
  have h : Real.sqrt 3<2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold deficit
  linarith only [h]

private theorem triple_sum (k : ℕ) :
    ∑ j ∈ range (3*k), tripleForce j = k*deficit := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1)=3*k+1+1+1 by omega,
      sum_range_succ,sum_range_succ,sum_range_succ,ih]
    have a : (3*k)%3=0 := by omega
    have b : (3*k+1)%3=1 := by omega
    have c : (3*k+1+1)%3=2 := by omega
    simp [tripleForce,deficit,a,b,c]
    ring

theorem pathForce_sum (k : ℕ) :
    ∑ j ∈ range (pathLength k), pathForce k j = k*deficit := by
  have he : pathLength k=3*k+1+1 := by unfold pathLength; omega
  conv_lhs => rw [he,sum_range_succ,sum_range_succ']
  -- Peel the two zero boundary drops; the inner terms are indexed by j+1.
  have hlast : pathForce k (3*k+1)=0 := by simpa [pathLength] using pathForce_last k
  rw [pathForce_zero,hlast]
  simp only [add_zero,zero_add]
  rw [← triple_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simpa using (pathForce_inside (k:=k) (j:=j+1) (by omega)
    (by have hh:=mem_range.mp hj; unfold pathLength; omega))

theorem pathForce_bounds {k j : ℕ} (hj : j<pathLength k) :
    -Real.sqrt 3/2≤pathForce k j ∧ pathForce k j≤1/2 := by
  have hz : 0≤Real.sqrt 3 := Real.sqrt_nonneg _
  by_cases h₀ : j=0
  · rw [h₀,pathForce_zero]
    constructor <;> linarith only [hz]
  by_cases he : j+1=pathLength k
  · have hj' : j=pathLength k-1 := by omega
    rw [hj',pathForce_last]
    constructor <;> linarith only [hz]
  · rw [pathForce_inside (by omega) (by omega)]
    unfold tripleForce
    split <;> (constructor <;> linarith only [hz])

def leaves (h : ℕ) : ℝ := (2:ℝ)^h

theorem leaves_pos (h : ℕ) : 0<leaves h := by unfold leaves; positivity

theorem leaves_ge_one (h : ℕ) : 1≤leaves h := by
  exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)

def seriesR (h k : ℕ) : ℝ := 1+2*(1-(leaves h)⁻¹)+(pathLength k:ℝ)/leaves h
def bridgeDrop (h k : ℕ) : ℝ := k*deficit/seriesR h k

theorem seriesR_ge_one (h k : ℕ) : 1≤seriesR h k := by
  have hi := (inv_le_one₀ (leaves_pos h)).2 (leaves_ge_one h)
  have hz : 0≤(pathLength k:ℝ)/leaves h :=
    div_nonneg (Nat.cast_nonneg _) (leaves_pos h).le
  unfold seriesR
  linarith only [hi,hz]

theorem seriesR_pos (h k : ℕ) : 0<seriesR h k := lt_of_lt_of_le zero_lt_one (seriesR_ge_one h k)

theorem seriesR_le_four {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h) : seriesR h k≤4 := by
  have hm := (div_le_one (leaves_pos h)).2 hM
  have hi := inv_nonneg.mpr (leaves_pos h).le
  unfold seriesR
  linarith only [hm,hi]

theorem bridgeDrop_nonneg (h k : ℕ) : 0≤bridgeDrop h k :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) deficit_pos.le) (seriesR_pos h k).le

theorem bridgeDrop_identity (h k : ℕ) :
    bridgeDrop h k*seriesR h k=k*deficit := by
  unfold bridgeDrop
  field_simp [(seriesR_pos h k).ne']

theorem bridgeDrop_lower {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h) :
    k*deficit/4≤bridgeDrop h k :=
  div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) deficit_pos.le)
    (seriesR_pos h k) (seriesR_le_four hM)

theorem bridgeDrop_upper (h k : ℕ) : bridgeDrop h k≤k*deficit := by
  have hh : k*deficit/(seriesR h k)≤k*deficit/1 :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) deficit_pos.le) zero_lt_one
      (seriesR_ge_one h k)
  simpa [bridgeDrop] using hh

theorem bridgeDrop_gt_one (h : ℕ) (hM : (pathLength 32:ℝ)≤leaves h) : 1<bridgeDrop h 32 := by
  have hh : Real.sqrt 3<7/4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb := bridgeDrop_lower hM
  unfold deficit at hb
  norm_num at hb
  linarith only [hb,hh]

#print axioms pathForce_sum
#print axioms bridgeDrop_lower
#print axioms bridgeDrop_gt_one

end
end DCB
