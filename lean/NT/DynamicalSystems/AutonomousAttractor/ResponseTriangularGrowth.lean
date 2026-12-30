import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFiberSegments

namespace AutonomousStrange

open Filter Set Function
open scoped Topology BigOperators
noncomputable section

namespace ResponseTriangular

/-- Two phase coordinates, one projective coordinate and one response
coordinate, with the iterated product (maximum) norm. -/
abbrev V := (ℝ × ℝ) × (ℝ × ℝ)

def phaseCLM : V →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst ℝ _ _
def thetaCLM : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp phaseCLM
def fiberCLM : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
def responseCLM : V →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)

/-- a is the fiber derivative; b, c, d are the phase-to-fiber,
phase-to-response and fiber-to-response couplings. -/
def step (ρ a b c d : ℝ) : V →L[ℝ] V :=
  phaseCLM.prod ((b • thetaCLM+a • fiberCLM).prod
    (c • thetaCLM+d • fiberCLM+ρ • responseCLM))

theorem step_apply (ρ a b c d : ℝ) (v : V) :
    step ρ a b c d v =
    (v.1,(b*v.1.1+a*v.2.1,c*v.1.1+d*v.2.1+ρ*v.2.2)) := by
  rfl

def iterate (ρ : ℝ) (a b c d : ℕ → ℝ) : ℕ → V →L[ℝ] V
  | 0 => ContinuousLinearMap.id ℝ V
  | n+1 => (step ρ (a n) (b n) (c n) (d n)).comp (iterate ρ a b c d n)

theorem iterate_phase (ρ : ℝ) (a b c d : ℕ→ℝ) (v : V) (n : ℕ) :
    (iterate ρ a b c d n v).1=v.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ContinuousLinearMap.comp_apply,step_apply,ih]

theorem phase_lower_norm (ρ : ℝ) (a b c d : ℕ→ℝ) (n : ℕ) :
    1≤‖iterate ρ a b c d n‖ := by
  let e : V := ((1,0),(0,0))
  have he : ‖e‖=1 := by norm_num [e,Prod.norm_def]
  have H := (iterate ρ a b c d n).le_opNorm e
  rw [he,mul_one,Prod.norm_def,iterate_phase] at H
  simpa only [e,Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one] using
    (le_max_left ‖e.1‖ ‖(iterate ρ a b c d n e).2‖).trans H

theorem fiber_iterate_formula (ρ : ℝ) (a b c d A : ℕ→ℝ)
    (hA : ∀ n, 0<A n) (h0 : A 0=1) (hStep : ∀ n, A (n+1)=a n*A n)
    (v : V) (n : ℕ) :
    (iterate ρ a b c d n v).2.1 =
      A n*v.2.1 + ∑ j ∈ Finset.range n, (A n/A (j+1))*(b j*v.1.1) := by
  induction n with
  | zero => simp [iterate,h0]
  | succ n ih =>
    have hSum : (∑ j ∈ Finset.range n, (A (n+1)/A (j+1))*(b j*v.1.1)) =
        a n*(∑ j ∈ Finset.range n, (A n/A (j+1))*(b j*v.1.1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hStep n]
      ring
    rw [iterate,ContinuousLinearMap.comp_apply,step_apply,iterate_phase,ih,
      Finset.sum_range_succ,div_self (hA (n+1)).ne',one_mul,hSum,hStep n]
    ring

theorem abs_theta_le (v : V) : |v.1.1|≤‖v‖ := by
  rw [Prod.norm_def,Prod.norm_def v.1,← Real.norm_eq_abs]
  exact (le_max_left _ _).trans (le_max_left _ _)

theorem abs_fiber_le (v : V) : |v.2.1|≤‖v‖ := by
  rw [Prod.norm_def,Prod.norm_def v.2,← Real.norm_eq_abs]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem abs_response_le (v : V) : |v.2.2|≤‖v‖ := by
  rw [Prod.norm_def,Prod.norm_def v.2,← Real.norm_eq_abs]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- One finite-window estimate. R bounds every fiber segment within the
first N steps; off-diagonal couplings bounded by B cost at most a quadratic
factor. Both neutral directions are left unchanged. -/
theorem norm_iterate_le (ρ : ℝ) (a b c d A : ℕ→ℝ)
    (hρ : |ρ| ≤ 1) (hA : ∀ n, 0<A n) (h0 : A 0=1)
    (hStep : ∀ n, A (n+1)=a n*A n) {B R : ℝ} (hB : 0≤B) (hR : 1≤R)
    (hb : ∀ j, |b j|≤B) (hc : ∀ j, |c j|≤B) (hd : ∀ j, |d j|≤B)
    (N : ℕ) (hSeg : ∀ i j : ℕ, i≤j → j≤N → A j/A i≤R) :
    ‖iterate ρ a b c d N‖ ≤ R*(1+(N:ℝ)*B)^2 := by
  have hRp : 0≤R := zero_le_one.trans hR
  apply (iterate ρ a b c d N).opNorm_le_bound (by positivity)
  intro v
  let X := R*(1+(N:ℝ)*B)*‖v‖
  have hX : 0≤X := by unfold X; positivity
  have hFx (n : ℕ) (hn : n≤N) : |(iterate ρ a b c d n v).2.1|≤X := by
    rw [fiber_iterate_formula ρ a b c d A hA h0 hStep v n]
    have hAn : A n≤R := by simpa only [h0,div_one] using hSeg 0 n (Nat.zero_le _) hn
    calc
      _ ≤ |A n*v.2.1|+|∑ j ∈ Finset.range n, (A n/A (j+1))*(b j*v.1.1)| := abs_add_le _ _
      _ ≤ R*‖v‖+∑ _j ∈ Finset.range n, R*(B*‖v‖) := by
        apply add_le_add
        · rw [abs_mul,abs_of_pos (hA n)]
          exact mul_le_mul hAn (abs_fiber_le v) (abs_nonneg _) hRp
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [abs_mul,abs_of_pos (div_pos (hA _) (hA _))]
          exact mul_le_mul (hSeg (j+1) n (Finset.mem_range.mp hj) hn)
            (mul_le_mul (hb j) (abs_theta_le v) (abs_nonneg _) hB) (by positivity) hRp
      _ = R*(1+(n:ℝ)*B)*‖v‖ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
      _ ≤ X := by
        unfold X
        have hnR : (n:ℝ)≤N := by exact_mod_cast hn
        gcongr
  have hUr (n : ℕ) (hn : n≤N) :
      |(iterate ρ a b c d n v).2.2|≤‖v‖+(n:ℝ)*(B*‖v‖+B*X) := by
    induction n with
    | zero => simpa only [iterate,ContinuousLinearMap.id_apply,Nat.cast_zero,zero_mul,add_zero] using abs_response_le v
    | succ n ih =>
      have hn' := (Nat.le_succ n).trans hn
      rw [iterate,ContinuousLinearMap.comp_apply,step_apply,iterate_phase]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
      simp only [abs_mul,Nat.cast_succ]
      have h₁ := mul_le_mul (hc n) (abs_theta_le v) (abs_nonneg _) hB
      have h₂ := mul_le_mul (hd n) (hFx n hn') (abs_nonneg _) hB
      have h₃ := mul_le_mul hρ (ih hn') (abs_nonneg _) zero_le_one
      rw [one_mul] at h₃
      linarith only [h₁,h₂,h₃]
  let M := R*(1+(N:ℝ)*B)^2
  have hOne : 1≤1+(N:ℝ)*B := le_add_of_nonneg_right (by positivity)
  have hM : 1≤M := by
    unfold M
    have hh : 1≤(1+(N:ℝ)*B)^2 := one_le_pow₀ hOne
    simpa only [one_mul] using mul_le_mul hR hh zero_le_one hRp
  have hMx : X≤M*‖v‖ := by
    unfold X M
    have hh : (1+(N:ℝ)*B)≤(1+(N:ℝ)*B)^2 := by
      rw [sq]
      exact le_mul_of_one_le_right (by positivity) hOne
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hRp) (norm_nonneg _)
  have hMu : ‖v‖+(N:ℝ)*(B*‖v‖+B*X) ≤ M*‖v‖ := by
    have hh : (1+(N:ℝ)*B)*‖v‖ ≤ X := by
      unfold X
      simpa only [one_mul,mul_assoc] using
        mul_le_mul_of_nonneg_right hR (show 0≤(1+(N:ℝ)*B)*‖v‖ by positivity)
    calc
      _ = (1+(N:ℝ)*B)*‖v‖+(N:ℝ)*B*X := by ring
      _ ≤ X+(N:ℝ)*B*X := add_le_add_left hh _
      _ = M*‖v‖ := by unfold X M; ring
  change ‖iterate ρ a b c d N v‖≤M*‖v‖
  rw [Prod.norm_def,iterate_phase,Prod.norm_def (iterate ρ a b c d N v).2,max_le_iff,max_le_iff]
  refine ⟨(le_max_left ‖v.1‖ ‖v.2‖).trans ?_,
    by rw [Real.norm_eq_abs]; exact (hFx N le_rfl).trans hMx,
    by rw [Real.norm_eq_abs]; exact (hUr N le_rfl).trans hMu⟩
  exact le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg v.1)) hM

theorem tendsto_log_affine_div (B : ℝ) (hB : 0≤B) :
    Tendsto (fun n : ℕ => Real.log (1+(n:ℝ)*B)/(n:ℝ)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hB with h|h
  · simp [← h]
  have hArg : Tendsto (fun n : ℕ => 1+(n:ℝ)*B) atTop atTop := by
    simpa only [add_comm,mul_comm] using
      tendsto_atTop_add_const_right atTop 1 (Tendsto.const_mul_atTop h tendsto_natCast_atTop_atTop)
  refine ((Real.tendsto_pow_log_div_mul_add_atTop B⁻¹ (-B⁻¹) 1 (inv_ne_zero h.ne')).comp
    hArg).congr ?_
  intro n
  simp only [comp_apply,pow_one]
  congr 1
  field_simp [h.ne']
  <;> ring

/-- Subexponential segment bounds leave the full section derivative with
largest logarithmic rate zero in the section norm. -/
theorem tendsto_triangular_log_rate (ρ : ℝ) (a b c d A : ℕ→ℝ)
    (hρ : |ρ|≤1) (hA : ∀ n, 0<A n) (h0 : A 0=1)
    (hStep : ∀ n, A (n+1)=a n*A n) {B : ℝ} (hB : 0≤B)
    (hb : ∀ j, |b j|≤B) (hc : ∀ j, |c j|≤B) (hd : ∀ j, |d j|≤B)
    (hSeg : ∀ ε>0, ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, i≤j → j≤N → A j/A i≤Real.exp (ε*(N:ℝ))) :
    Tendsto (fun n : ℕ => Real.log ‖iterate ρ a b c d n‖/(n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₃ : 0<ε/3 := by positivity
  filter_upwards [hSeg (ε/3) hε₃,(tendsto_log_affine_div B hB).eventually (gt_mem_nhds hε₃),
    eventually_gt_atTop (0:ℕ)] with n hn hnLog hn0
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hlo := phase_lower_norm ρ a b c d n
  have hpos := zero_lt_one.trans_le hlo
  have hZ : 0≤Real.log ‖iterate ρ a b c d n‖/(n:ℝ) :=
    div_nonneg (Real.log_nonneg hlo) hnR.le
  have hR : 1≤Real.exp ((ε/3)*(n:ℝ)) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hup := Real.log_le_log hpos (norm_iterate_le ρ a b c d A hρ hA h0 hStep hB hR hb hc hd n hn)
  have hAffine : 0<1+(n:ℝ)*B := by positivity
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hAffine.ne'),Real.log_exp,Real.log_pow] at hup
  have hh := (div_lt_iff₀ hnR).mp hnLog
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hZ]
  exact (div_lt_iff₀ hnR).mpr (by linarith only [hup,hh])

#print axioms fiber_iterate_formula
#print axioms norm_iterate_le
#print axioms tendsto_triangular_log_rate

end ResponseTriangular
end
end AutonomousStrange
