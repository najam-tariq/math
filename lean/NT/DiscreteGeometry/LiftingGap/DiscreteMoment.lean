import NT.DiscreteGeometry.LiftingGap.Modulation

namespace CohnElkies
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def discarded (f : ℝ → ℝ) (x : ℝ) (n : ℤ) : ℝ :=
  if n=(-1:ℤ) ∨ n=0 then 0 else -f (x+n)

def sampleWeight (f : ℝ → ℝ) (x : ℝ) (n : ℤ) : ℝ :=
  (n:ℝ)^2*discarded f x n

theorem small_steps_tendsto : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem small_steps_pos (n : ℕ) : 0<((n:ℝ)+1)⁻¹ := by positivity

theorem kernel_limit (x : ℝ) :
    Tendsto (fun n : ℕ => kernel (((n:ℝ)+1)⁻¹) x/(((n:ℝ)+1)⁻¹)^2)
      atTop (𝓝 (2*Real.pi^2*x^2)) := by
  have harg : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹*x) atTop (𝓝 0) := by
    simpa only [zero_mul] using small_steps_tendsto.mul_const x
  have hs : Tendsto (fun n : ℕ => squaredSinc (((n:ℝ)+1)⁻¹*x)) atTop (𝓝 1) := by
    have H := squaredSinc_cont.continuousAt.tendsto.comp harg
    simpa only [squaredSinc,mul_zero,Real.sinc_zero,one_pow] using H
  simpa only [kernel_quotient (small_steps_pos _).ne',mul_one] using
    (tendsto_const_nhds (x := 2*Real.pi^2*x^2)).mul hs

namespace OptimalInput
variable {f : ℝ → ℝ} {b : ℝ}

theorem discarded_nn (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) (n : ℤ) :
    0 ≤ discarded f x n := by
  by_cases hn : n=(-1:ℤ) ∨ n=0
  · simp [discarded,hn]
  · rw [discarded,if_neg hn,neg_nonneg]
    apply h.sign_f
    have hC : n ≤ -2 ∨ 1 ≤ n := by omega
    rcases hC with hn'|hn'
    · have h' : (n:ℝ) ≤ -2 := by exact_mod_cast hn'
      rw [abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.2]
    · have h' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn'
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.1]

theorem discarded_le_abs (f : ℝ → ℝ) (x : ℝ) (n : ℤ) :
    |discarded f x n| ≤ |f (x+n)| := by
  by_cases hn : n=(-1:ℤ) ∨ n=0 <;> simp [discarded,hn]

theorem kernel_bdd (r t : ℝ) : kernel r t ≤ 2 := by
  unfold kernel cosine
  linarith only [Real.neg_one_le_cos (2*Real.pi*r*t)]

theorem discarded_kernel_total_le (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) (r : ℝ) :
    (∑' n : ℤ, (discarded f x n*kernel r n)) ≤ f (x-1)*kernel r (-1) := by
  have hu : Summable (fun n : ℤ => discarded f x n*kernel r n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.discarded_nn hx n) (kernel_nonneg _ _))
      ?_ ((h.abs_translates x).mul_right 2)
    intro n
    have hL := discarded_le_abs f x n
    rw [abs_of_nonneg (h.discarded_nn hx n)] at hL
    exact mul_le_mul hL (kernel_bdd _ _) (kernel_nonneg _ _) (abs_nonneg _)
  have hc (n : ℤ) : f (x+n)*kernel r n =
      (if n=(-1:ℤ) then f (x-1)*kernel r (-1) else 0) - discarded f x n*kernel r n := by
    by_cases hn : n=(-1:ℤ)
    · subst n; simp [discarded,sub_eq_add_neg]
    · by_cases hh : n=0
      · subst n; simp [discarded,kernel,cosine]
      · simp [discarded,hn,hh]
  have h₀ := h.nonnegative_modulation_kernel r x
  simp_rw [hc] at h₀
  rw [Summable.tsum_sub (hasSum_ite_eq (-1:ℤ) _).summable hu,
    (hasSum_ite_eq (-1:ℤ) _).tsum_eq,sub_nonneg] at h₀
  exact h₀

theorem discarded_kernel_finite (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (r : ℝ) (I : Finset ℤ) :
    ∑ n ∈ I, discarded f x n*kernel r n ≤ f (x-1)*kernel r (-1) := by
  have hu : Summable (fun n : ℤ => discarded f x n*kernel r n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.discarded_nn hx n) (kernel_nonneg _ _))
      ?_ ((h.abs_translates x).mul_right 2)
    intro n
    have hL := discarded_le_abs f x n
    rw [abs_of_nonneg (h.discarded_nn hx n)] at hL
    exact mul_le_mul hL (kernel_bdd _ _) (kernel_nonneg _ _) (abs_nonneg _)
  exact (hu.sum_le_tsum I (fun n _ => mul_nonneg (h.discarded_nn hx n) (kernel_nonneg _ _))).trans
    (h.discarded_kernel_total_le hx r)

theorem sample_finite_moment (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (I : Finset ℤ) : ∑ n ∈ I, sampleWeight f x n ≤ f (x-1) := by
  let r (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  let c := 2*Real.pi^2
  have hL : Tendsto (fun k : ℕ => ∑ n ∈ I, discarded f x n*(kernel (r k) n/(r k)^2))
      atTop (𝓝 (∑ n ∈ I, discarded f x n*(c*(n:ℝ)^2))) := by
    exact tendsto_finset_sum I (fun n _ => (kernel_limit n).const_mul _)
  have hR : Tendsto (fun k : ℕ => f (x-1)*(kernel (r k) (-1)/(r k)^2))
      atTop (𝓝 (c*f (x-1))) := by
    have h := (kernel_limit (-1)).const_mul (f (x-1))
    have he : f (x-1)*(2*Real.pi^2*(-1:ℝ)^2) = c*f (x-1) := by unfold c; ring
    rwa [he] at h
  have hu (k : ℕ) : (∑ n ∈ I, discarded f x n*(kernel (r k) n/(r k)^2))
      ≤ f (x-1)*(kernel (r k) (-1)/(r k)^2) := by
    simp_rw [←mul_div_assoc]
    rw [←Finset.sum_div]
    exact div_le_div_of_nonneg_right (h.discarded_kernel_finite hx (r k) I) (sq_nonneg _)
  have H := le_of_tendsto_of_tendsto' hL hR hu
  have Hp : 0<c := by unfold c; positivity
  apply (mul_le_mul_iff_of_pos_left Hp).1
  rw [Finset.mul_sum]
  convert H using 2
  unfold sampleWeight
  ring

theorem sample_moment (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    Summable (sampleWeight f x) ∧ (∑' n : ℤ, sampleWeight f x n) ≤ f (x-1) :=
  ⟨summable_of_sum_le (fun n => mul_nonneg (sq_nonneg _) (h.discarded_nn hx n))
      (h.sample_finite_moment hx),
    Real.tsum_le_of_sum_le (fun n => mul_nonneg (sq_nonneg _) (h.discarded_nn hx n))
      (h.sample_finite_moment hx)⟩

end OptimalInput
end
end CohnElkies
