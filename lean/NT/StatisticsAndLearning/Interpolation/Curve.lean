import NT.StatisticsAndLearning.Interpolation.PoissonLimit
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace EMC

open Filter Set Finset ProbabilityTheory
open scoped NNReal Topology BigOperators

noncomputable section

theorem poissonCurve_zero : poissonCurve 0=0 := by
  unfold poissonCurve
  rw [tsum_eq_single 0 (fun j hj=>?_ )]
  · simp [minority_one]
  · simp [poissonPMFReal,zero_pow hj]

set_option maxHeartbeats 1000000 in
theorem poissonCurve_cont : Continuous poissonCurve := by
  apply continuous_iff_continuousAt.mpr
  intro r
  let R := (r:ℝ)+1
  apply tendsto_tsum_of_dominated_convergence (bound:=fun j=>R^j/(j.factorial:ℝ))
    (f:=fun u j=>poissonPMFReal u j*minority (j+1))
    (g:=fun j=>poissonPMFReal r j*minority (j+1))
    (Real.summable_pow_div_factorial R)
  · intro j
    have h : Continuous (fun u : ℝ≥0=>poissonPMFReal u j*minority (j+1)) := by
      unfold poissonPMFReal
      fun_prop
    exact h.continuousAt
  · have hr : r<r+1 := by exact lt_add_of_pos_right _ zero_lt_one
    filter_upwards [Iio_mem_nhds hr] with u hu
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg poissonPMFReal_nonneg (minority_nonneg _))]
    refine (mul_le_of_le_one_right poissonPMFReal_nonneg ((minority_le_half _).trans (by norm_num))).trans ?_
    unfold poissonPMFReal
    have he : Real.exp (-(u:ℝ))≤1 := (Real.exp_le_one_iff).2 (by simp)
    have hul : (u:ℝ)≤R := by exact_mod_cast hu.le
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_left (pow_nonneg u.coe_nonneg _) he).trans
      (pow_le_pow_left₀ u.coe_nonneg hul _)

theorem poisson_add_mass (r s : ℝ≥0) (n : ℕ) :
    (∑ p∈Finset.antidiagonal n, poissonPMFReal r p.1*poissonPMFReal s p.2) =
    poissonPMFReal (r+s) n := by
  have hp : ((r:ℝ)+(s:ℝ))^n/(n.factorial:ℝ) =
      ∑ i∈Finset.range (n+1),
         ((r:ℝ)^i/(i.factorial:ℝ))*((s:ℝ)^(n-i)/((n-i).factorial:ℝ)) := by
    rw [add_pow,sum_div]
    refine sum_congr rfl (fun i hi=>?_ )
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have he : (n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ)=(n.factorial:ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    have hc : (n.choose i:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hi').ne'
    rw [←he]
    field_simp [hc]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>poissonPMFReal r i*poissonPMFReal s j)]
  unfold poissonPMFReal
  push_cast
  rw [neg_add,Real.exp_add,mul_div_assoc,hp,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem poisson_joint_summable (r s : ℝ≥0) (f : ℕ×ℕ→ℝ)
    (h0 : ∀ i, 0≤f i) (h1 : ∀ i, f i≤1) :
    Summable (fun i : ℕ×ℕ=>poissonPMFReal r i.1*poissonPMFReal s i.2*f i) := by
  have hP (i : ℕ×ℕ) : 0≤poissonPMFReal r i.1*poissonPMFReal s i.2 :=
    mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg
  refine Summable.of_nonneg_of_le (fun i=>mul_nonneg (hP i) (h0 i))
    (fun i=>mul_le_of_le_one_right (hP i) (h1 i)) ?_
  exact (poissonPMFRealSum r).summable.mul_of_nonneg (poissonPMFRealSum s).summable
    (fun _=>poissonPMFReal_nonneg) (fun _=>poissonPMFReal_nonneg)

theorem poissonCurve_joint (r s : ℝ≥0) :
    poissonCurve (r+s) =
      ∑' i : ℕ×ℕ, poissonPMFReal r i.1*poissonPMFReal s i.2*minority (i.1+i.2+1) := by
  let f (i : ℕ×ℕ) := poissonPMFReal r i.1*poissonPMFReal s i.2*minority (i.1+i.2+1)
  have hf := poisson_joint_summable r s (fun i=>minority (i.1+i.2+1))
    (fun _=>minority_nonneg _) (fun _=>(minority_le_half _).trans (by norm_num))
  rw [← sigmaAntidiagonalEquivProd.tsum_eq f]
  have hs : Summable (f ∘ sigmaAntidiagonalEquivProd) :=
    (sigmaAntidiagonalEquivProd.summable_iff).2 hf
  change poissonCurve (r+s)=∑' p, (f ∘ sigmaAntidiagonalEquivProd) p
  rw [hs.tsum_sigma' (fun n=>(hasSum_fintype _).summable)]
  unfold poissonCurve
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  change _=∑ b : ↥(Finset.antidiagonal n), f b.val
  rw [Finset.sum_coe_sort,←poisson_add_mass,sum_mul]
  apply sum_congr rfl
  intro p hp
  have he : p.1+p.2=n := Finset.mem_antidiagonal.mp hp
  change (poissonPMFReal r p.1*poissonPMFReal s p.2)*minority (n+1) =
      poissonPMFReal r p.1*poissonPMFReal s p.2*minority (p.1+p.2+1)
  rw [he]

theorem poissonCurve_joint_left (r s : ℝ≥0) :
    poissonCurve r =
      ∑' i : ℕ×ℕ, poissonPMFReal r i.1*poissonPMFReal s i.2*minority (i.1+1) := by
  have hf := poisson_joint_summable r s (fun i=>minority (i.1+1))
    (fun _=>minority_nonneg _) (fun _=>(minority_le_half _).trans (by norm_num))
  rw [hf.tsum_prod]
  · unfold poissonCurve
    apply tsum_congr
    intro i
    rw [show (fun j=>poissonPMFReal r i*poissonPMFReal s j*minority (i+1)) =
        (fun j=>(poissonPMFReal r i*minority (i+1))*poissonPMFReal s j) by funext; ring,
      tsum_mul_left,(poissonPMFRealSum s).tsum_eq,mul_one]

theorem poissonCurve_strict : StrictMono poissonCurve := by
  intro r s hrs
  obtain ⟨d,hd,he⟩ := exists_pos_add_of_lt hrs
  rw [←he,poissonCurve_joint r d,poissonCurve_joint_left r d]
  have h (p : ℕ×ℕ) : poissonPMFReal r p.1*poissonPMFReal d p.2*minority (p.1+1)≤
      poissonPMFReal r p.1*poissonPMFReal d p.2*minority (p.1+p.2+1) :=
    mul_le_mul_of_nonneg_left (minority_mono (by omega)) (mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)
  have h0 : 0<poissonPMFReal r 0 := by simpa [poissonPMFReal] using Real.exp_pos (-(r:ℝ))
  have h1 : 0<poissonPMFReal d 1 := poissonPMFReal_pos hd
  have hlt : poissonPMFReal r 0*poissonPMFReal d 1*minority 1 <
      poissonPMFReal r 0*poissonPMFReal d 1*minority 2 := by
    rw [minority_one,minority_two,mul_zero]
    exact mul_pos (mul_pos h0 h1) (by norm_num)
  exact Summable.tsum_lt_tsum (i:=(0,1)) h hlt
    (poisson_joint_summable r d (fun p=>minority (p.1+1)) (fun _=>minority_nonneg _)
      (fun _=>(minority_le_half _).trans (by norm_num)))
    (poisson_joint_summable r d (fun p=>minority (p.1+p.2+1)) (fun _=>minority_nonneg _)
      (fun _=>(minority_le_half _).trans (by norm_num)))

#print axioms poissonCurve_cont
#print axioms poissonCurve_strict
end
end EMC
