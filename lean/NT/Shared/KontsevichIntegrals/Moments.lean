import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

namespace KontsevichPotential

open ProbabilityTheory MeasureTheory
open scoped BigOperators NNReal

/-- Actual moments of the centered normalized real Gaussian. -/
noncomputable def moment (v : ℝ≥0) (n : ℕ) : ℝ :=
  ∫ x : ℝ, x^n ∂gaussianReal 0 v

theorem moment_eq_derivative (v : ℝ≥0) (n : ℕ) :
    moment v n=iteratedDeriv n (mgf id (gaussianReal 0 v)) 0 := by
  simpa only [moment,Pi.pow_apply,id_eq] using
    (iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) n).symm

theorem moment_zero (v : ℝ≥0) : moment v 0=1 := by
  simp [moment]

theorem moment_one (v : ℝ≥0) : moment v 1=0 := by
  simp [moment,integral_id_gaussianReal]

private theorem mgf_derivative (v : ℝ≥0) :
    deriv (mgf id (gaussianReal 0 v)) = fun t => (v:ℝ)*(t*mgf id (gaussianReal 0 v) t) := by
  funext t
  rw [mgf_id_gaussianReal]
  simp only [zero_mul,zero_add]
  have he : HasDerivAt (fun t : ℝ => (v:ℝ)*t^2/2) ((v:ℝ)*t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (v:ℝ)).div_const 2 using 1
    simp
    ring
  rw [he.exp.deriv]
  ring

private theorem iteratedDeriv_id_mul_zero (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (n : ℕ) :
    iteratedDeriv (n+1) (fun t => t*g t) 0=(n+1:ℕ)*iteratedDeriv n g 0 := by
  have hi : ContDiffAt ℝ ((n+1:ℕ) : WithTop ℕ∞) id (0:ℝ) := contDiffAt_id
  have hj : ContDiffAt ℝ ((n+1:ℕ) : WithTop ℕ∞) g 0 := (hg.of_le le_top).contDiffAt
  change iteratedDeriv (n+1) (fun t => id t*g t) 0 = _
  rw [iteratedDeriv_fun_mul hi hj]
  have hid (k : ℕ) : iteratedDeriv k (id : ℝ → ℝ) 0=if k=1 then 1 else 0 :=
    iteratedDeriv_fun_id_zero
  rw [Finset.sum_eq_single 1]
  · simp [hid,Nat.choose_one_right]
  · intro j _ hj
    simp [hid,hj]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- The actual Gaussian moments satisfy the Wick pairing recurrence. -/
theorem moment_succ_succ (v : ℝ≥0) (n : ℕ) :
    moment v (n+2) = (n+1:ℕ)*(v:ℝ)*moment v n := by
  let g := mgf id (gaussianReal 0 v)
  have hg : ContDiff ℝ ⊤ g := by
    unfold g
    rw [mgf_id_gaussianReal]
    fun_prop
  rw [moment_eq_derivative,moment_eq_derivative]
  change iteratedDeriv ((n+1)+1) g 0 = _
  rw [iteratedDeriv_succ',show deriv g=(fun t => (v:ℝ)*(t*g t)) from mgf_derivative v,
    iteratedDeriv_const_mul_field,iteratedDeriv_id_mul_zero g hg n]
  ring

theorem moment_two (v : ℝ≥0) : moment v 2=v := by
  norm_num [moment_succ_succ v 0,moment_zero]

theorem moment_three (v : ℝ≥0) : moment v 3=0 := by
  norm_num [moment_succ_succ v 1,moment_one]

theorem moment_four (v : ℝ≥0) : moment v 4=3*(v:ℝ)^2 := by
  norm_num [moment_succ_succ v 2,moment_two]
  ring

theorem moment_five (v : ℝ≥0) : moment v 5=0 := by
  norm_num [moment_succ_succ v 3,moment_three]

theorem moment_six (v : ℝ≥0) : moment v 6=15*(v:ℝ)^3 := by
  norm_num [moment_succ_succ v 4,moment_four]
  ring

#print axioms moment_succ_succ
#print axioms moment_six

end KontsevichPotential
