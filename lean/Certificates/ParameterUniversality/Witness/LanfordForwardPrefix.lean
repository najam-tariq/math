import Witness.LanfordEigenSeed

namespace FeigenbaumTangency
open Set Function
noncomputable section
open LanfordGrid

private theorem weight_norm_eq (v : WienerCoeffs) :
    ‖lanfordWeight v‖=‖v‖+9*|v 0| := by
  rw [wiener_norm_tail_eq (lanfordWeight v),wiener_norm_tail_eq v,lanfordWeight_zero]
  simp_rw [lanfordWeight_tail]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
  ring

theorem lanford_tight_center_margin :
    ‖tightWeightedCenter-lanfordWeightedCenter‖≤(6:ℝ)/100000 := by
  let d := subRaw tightRow oldRow
  have h : (mass d+9*|d.getD 0 0|)*100000 ≤ 6*unit := by decide +kernel
  have hr : ((mass d:ℝ)+9*|((d.getD 0 0:ℤ):ℝ)|)*100000 ≤ 6*(unit:ℝ) := by exact_mod_cast h
  have he : lanfordWeight (coeffs oldRow unit)=lanfordWeightedCenter := by
    rw [oldRow_rep,lanfordWeight_unweight]
  rw [tightWeightedCenter,←he,←lanfordWeight_sub_for_modulus,←coeffs_subRaw,weight_norm_eq,
    norm_coeffs _ unit_pos,coeffs_apply,abs_div,abs_of_pos unitR_pos,←mul_div_assoc,←add_div]
  change ((mass d:ℝ)+9*|((d.getD 0 0:ℤ):ℝ)|)/(unit:ℝ) ≤ _
  apply (div_le_iff₀ unitR_pos).2
  linarith only [hr]

theorem lanford_tight_center_return_residual :
    ‖lanfordWeightedReturn tightWeightedCenter-tightWeightedCenter‖≤(11:ℝ)/10^26 := by
  have h := residualUpper_sound tightRow tightScale_pos tightGuards.1 tightGuards.2
  have ha : (residualUpper tightRow:ℝ)*10^27 ≤ 11*(unit:ℝ) := by exact_mod_cast tightResidual_arithmetic
  have he := h.trans ((div_le_iff₀ unitR_pos).2 (show
    (residualUpper tightRow:ℝ)≤((11:ℝ)/10^27)*(unit:ℝ) by linarith only [ha]))
  rw [tightWeightedCenter,lanfordWeightedReturn,lanford_unweight_weight,←lanfordWeight_sub_for_modulus]
  exact ((lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))).trans_eq (by norm_num)

/-- A first-order approximation on any whole translated norm ball inside
the certified domain; it is uniform for all magnitudes allowed there. -/
theorem lanford_return_quadratic_on_ball {c y : WienerCoeffs}
    (hBall : Metric.closedBall c ‖y-c‖ ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    ‖lanfordWeightedReturn y-lanfordWeightedReturn c-lanfordReturnDerivative c (y-c)‖≤
      150000*‖y-c‖^2 := by
  let A := lanfordReturnDerivative c
  let f := fun x : WienerCoeffs => lanfordWeightedReturn x-A x
  let df := fun x => lanfordReturnDerivative x-A
  let K := 150000*‖y-c‖
  let B := Metric.closedBall c ‖y-c‖
  have hcB : c∈B := Metric.mem_closedBall_self (norm_nonneg _)
  have hyB : y∈B := Metric.mem_closedBall.mpr (by rw [dist_eq_norm])
  have hD (x : WienerCoeffs) (hx : x∈B) : HasFDerivWithinAt f (df x) B x :=
    ((lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist (hBall hx))).sub
      (A.hasFDerivAt (x:=x))).hasFDerivWithinAt
  have hBound (x : WienerCoeffs) (hx : x∈B) : ‖df x‖ ≤ K := by
    have hx' : ‖x-c‖≤‖y-c‖ := by
      simpa only [B,Metric.mem_closedBall,dist_eq_norm] using hx
    exact (lanfordReturnDerivative_variation_le (hBall hx) (hBall hcB)).trans
      (mul_le_mul_of_nonneg_left hx' (by norm_num))
  have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜:=ℝ)
    hD hBound (convex_closedBall c ‖y-c‖) hcB hyB
  have hf : f y-f c=lanfordWeightedReturn y-lanfordWeightedReturn c-A (y-c) := by
    dsimp only [f]
    rw [map_sub]
    abel
  rw [hf] at hh
  exact hh.trans_eq (by dsimp only [K]; ring)

def lanfordTrialLine (t : ℝ) : WienerCoeffs := tightWeightedCenter+t • trialVector

def lanfordTrialLineBudget (T : ℝ) : ℝ :=
  (11:ℝ)/10^26+(3:ℝ)/10^24*T+200000*T^2

/-- A single residual for the rational trial line, with all terms
measured against the infinite return. -/
theorem lanford_trial_line_step {t T : ℝ} (ht : |t| ≤ T) (hT : T≤(1:ℝ)/100000) :
    ‖lanfordWeightedReturn (lanfordTrialLine t)-lanfordTrialLine (trialLambda*t)‖≤
      lanfordTrialLineBudget T := by
  let q := tightWeightedCenter
  let v := trialVector
  let A := lanfordReturnDerivative q
  let y := lanfordTrialLine t
  have hT0 : 0 ≤ T := (abs_nonneg t).trans ht
  have hDist : ‖y-q‖=|t| *‖v‖ := by
    change ‖q+t • v-q‖=_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have hDistLe : ‖y-q‖ ≤ T*((115:ℝ)/100) := by
    rw [hDist]
    exact mul_le_mul ht trialVector_norm (norm_nonneg _) hT0
  have hBall : Metric.closedBall q ‖y-q‖ ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
    intro z hz
    have h := dist_triangle z q lanfordWeightedCenter
    rw [dist_eq_norm z q,dist_eq_norm q lanfordWeightedCenter,dist_eq_norm z lanfordWeightedCenter] at h
    have hz' : ‖z-q‖≤‖y-q‖ := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have hc : ‖q-lanfordWeightedCenter‖≤(6:ℝ)/100000 := lanford_tight_center_margin
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    linarith only [h,hz',hDistLe,hT,hc]
  have hQ := lanford_return_quadratic_on_ball hBall
  have hQ' : ‖lanfordWeightedReturn y-lanfordWeightedReturn q-A (y-q)‖ ≤ 200000*T^2 := by
    have hSq := pow_le_pow_left₀ (norm_nonneg (y-q)) hDistLe 2
    have h := mul_le_mul_of_nonneg_left hSq (by norm_num : (0:ℝ) ≤ 150000)
    exact (hQ.trans h).trans (by nlinarith only [sq_nonneg T])
  have hC : ‖lanfordWeightedReturn q-q‖≤(11:ℝ)/10^26 := lanford_tight_center_return_residual
  have hEig : ‖t • (A v-trialLambda • v)‖≤((3:ℝ)/10^24)*T := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm |t|]
    exact mul_le_mul tight_center_eigen_residual ht (abs_nonneg _) (by positivity)
  have hForm : lanfordWeightedReturn y-lanfordTrialLine (trialLambda*t)=
      (lanfordWeightedReturn y-lanfordWeightedReturn q-A (y-q))+
      (lanfordWeightedReturn q-q)+t • (A v-trialLambda • v) := by
    dsimp only [y,lanfordTrialLine,q,v] at *
    change _=_+(lanfordWeightedReturn tightWeightedCenter-tightWeightedCenter)+_
    have hy : tightWeightedCenter+t • trialVector-tightWeightedCenter=t • trialVector :=
      add_sub_cancel_left _ _
    rw [hy,map_smul,smul_sub,smul_smul,mul_comm t trialLambda]
    abel
  rw [hForm]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hQ' hC))
    hEig)).trans_eq (by unfold lanfordTrialLineBudget; ring)

/-- Upper bound for the magnitude of the line parameter at each step. -/
def lanfordPrefixParameter (n : ℕ) : ℚ := (372945541:ℚ)/10^24*((47:ℚ)/10)^n

/-- Rational prefix budgets; evaluation does not use a numerical
approximation of the curve or of a nonlinear iterate. -/
def lanfordPrefixBudget : ℕ→ℚ
  | 0 => (113:ℚ)/10^24
  | n+1 => 6*lanfordPrefixBudget n+(11:ℚ)/10^26+
      (3:ℚ)/10^24*lanfordPrefixParameter n+200000*lanfordPrefixParameter n^2

theorem lanford_prefix_parameter_le (n : ℕ) (hn : n ≤ 8) :
    lanfordPrefixParameter n≤(9:ℚ)/10^11 := by
  interval_cases n <;> decide +kernel

theorem lanford_prefix_budget_le (n : ℕ) (hn : n ≤ 8) :
    lanfordPrefixBudget n≤(3:ℚ)/10^16 := by
  interval_cases n <;> decide +kernel

theorem lanford_prefix_budget_nonneg (n : ℕ) : 0 ≤ lanfordPrefixBudget n := by
  induction n with
  | zero => norm_num [lanfordPrefixBudget]
  | succ n ih =>
    have h : 0 ≤ lanfordPrefixParameter n := by unfold lanfordPrefixParameter; positivity
    unfold lanfordPrefixBudget
    positivity

theorem lanford_prefix_lambda_parameter (s : ℝ) (hs : s∈Icc lanfordForwardTrialLow lanfordForwardTrialHigh)
    (n : ℕ) : |-(trialLambda^n*s)|≤(lanfordPrefixParameter n:ℝ) := by
  have h0 : 0 ≤ s := (by norm_num [lanfordForwardTrialLow] : 0 ≤ lanfordForwardTrialLow).trans hs.1
  have hL : 0 ≤ trialLambda := by linarith only [trialLambda_bounds.1]
  have hU : trialLambda≤(47:ℝ)/10 := by linarith only [trialLambda_bounds.2]
  rw [abs_neg,abs_of_nonneg (mul_nonneg (pow_nonneg hL _) h0)]
  unfold lanfordPrefixParameter lanfordForwardTrialHigh at *
  push_cast
  rw [mul_comm ((372945541:ℝ)/10^24)]
  exact mul_le_mul (pow_le_pow_left₀ hL hU _) hs.2 h0 (by positivity)

/-- Actual forward iterates through step eight, uniformly for the full
trial bracket, with no numerical orbit residuals as hypotheses. -/
theorem exists_lanford_forward_prefix_eight :
    let I := Icc lanfordForwardTrialLow lanfordForwardTrialHigh
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧ ∀ s∈I, ∀ n ≤ 8,
      let u := (lanfordWeightedReturn^[n]) (Ψ s)
      ‖u-lanfordTrialLine (-(trialLambda^n*s))‖≤(lanfordPrefixBudget n:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 := by
  obtain ⟨Ψ,hΨ,hInit⟩ := exists_lanford_forward_trial_bracket
  refine ⟨Ψ,hΨ,fun s hs => ?_⟩
  let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
  let c := fun n : ℕ => lanfordTrialLine (-(trialLambda^n*s))
  have hQ : ‖tightWeightedCenter-lanfordWeightedCenter‖≤(6:ℝ)/100000 := lanford_tight_center_margin
  have hCenter (n : ℕ) (hn : n ≤ 8) :
      Metric.closedBall (c n) (lanfordPrefixBudget n:ℝ) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
    intro z hz
    have ht := lanford_prefix_lambda_parameter s hs n
    have hMax : (lanfordPrefixParameter n:ℝ)≤(9:ℝ)/10^11 := by
      have hh := (Rat.cast_le (K:=ℝ)).2 (lanford_prefix_parameter_le n hn)
      norm_num at hh ⊢
      exact hh
    have hr : (lanfordPrefixBudget n:ℝ)≤(3:ℝ)/10^16 := by
      have hh := (Rat.cast_le (K:=ℝ)).2 (lanford_prefix_budget_le n hn)
      norm_num at hh ⊢
      exact hh
    have hz' : ‖z-c n‖≤(lanfordPrefixBudget n:ℝ) := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have hc : ‖c n-tightWeightedCenter‖≤((9:ℝ)/10^11)*((115:ℝ)/100) := by
      change ‖tightWeightedCenter+(-(trialLambda^n*s)) • trialVector-tightWeightedCenter‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ht.trans hMax) trialVector_norm (norm_nonneg _) (by positivity)
    have h₁ := dist_triangle z (c n) tightWeightedCenter
    have h₂ := dist_triangle z tightWeightedCenter lanfordWeightedCenter
    simp only [dist_eq_norm] at h₁ h₂
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    linarith only [h₁,h₂,hz',hc,hr,hQ]
  have hErr (n : ℕ) (hn : n ≤ 8) : ‖u n-c n‖≤(lanfordPrefixBudget n:ℝ) := by
    induction n with
    | zero =>
      simpa only [u,c,lanfordTrialLine,lanfordPrefixBudget,iterate_zero_apply,pow_zero,one_mul,
        neg_smul,←sub_eq_add_neg,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (hInit s hs).2
    | succ n ih =>
      have hn' : n ≤ 8 := (Nat.le_succ n).trans hn
      have hT : (lanfordPrefixParameter n:ℝ)≤(1:ℝ)/100000 := by
        have ht : (lanfordPrefixParameter n:ℝ)≤(9:ℝ)/10^11 := by
          have hh := (Rat.cast_le (K:=ℝ)).2 (lanford_prefix_parameter_le n hn')
          norm_num at hh ⊢
          exact hh
        exact ht.trans (by norm_num)
      have hstep := lanford_trial_line_step (lanford_prefix_lambda_parameter s hs n) hT
      have hMul : trialLambda * -(trialLambda^n*s)=-(trialLambda^(n+1)*s) := by rw [pow_succ]; ring
      rw [hMul] at hstep
      have hstep' : ‖lanfordWeightedReturn (c n)-c (n+1)‖≤
          lanfordTrialLineBudget (lanfordPrefixParameter n:ℝ) := hstep
      have hS : LanfordForwardStep (c n) (c (n+1)) (lanfordPrefixBudget n:ℝ)
          (lanfordPrefixBudget (n+1):ℝ) 6 (lanfordTrialLineBudget (lanfordPrefixParameter n:ℝ)) := by
        refine ⟨fun q hq => (lanfordUnweight_domain_of_weighted_dist (hCenter n hn' hq)).forwardDomain,
          ?_,hstep',?_,by norm_num⟩
        · intro q hq
          rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist
            (hCenter n hn' hq))).fderiv]
          exact lanfordReturn_derivative_norm_le_six (hCenter n hn' hq)
        · unfold lanfordTrialLineBudget
          rw [lanfordPrefixBudget]
          push_cast
          linarith only []
      change ‖(lanfordWeightedReturn^[n+1]) (Ψ s)-c (n+1)‖≤(lanfordPrefixBudget (n+1):ℝ)
      rw [Function.iterate_succ_apply']
      exact hS.map_ball (ih hn')
  intro n hn
  have huB := hCenter n hn (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hErr n hn))
  refine ⟨hErr n hn,huB,?_⟩
  rw [lanfordRealCoeffMap_endpoint]
  have hh := (lanfordUnweight_domain_of_weighted_dist huB).scale_interval.1
  change (399:ℝ)/1000 ≤ lanfordUnweight (u n) 0-1 at hh
  rw [lanfordUnweight_zero] at hh
  linarith only [hh]

/-- A continuous, parameter-dependent input at step eight. The first
eight steps are exact real returns and have strictly negative endpoints. -/
theorem exists_lanford_forward_input_eight :
    let I := Icc lanfordForwardTrialLow lanfordForwardTrialHigh
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧
      ContinuousOn (fun s => (lanfordWeightedReturn^[8]) (Ψ s)) I ∧
      ∀ s∈I,
        let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
        ‖u 8-lanfordTrialLine (-(trialLambda^8*s))‖≤(3:ℝ)/10^16 ∧
        (∀ n≤8, lanfordRealCoeffMap (u n) 1≤ -(399:ℝ)/1000) ∧
        ∀ n<8, EqOn (lanfordRealCoeffMap (u (n+1)))
          (normalizedRealReturn (lanfordRealCoeffMap (u n))) (Icc (-1:ℝ) 1) := by
  obtain ⟨Ψ,hΨ,hPrefix⟩ := exists_lanford_forward_prefix_eight
  let I := Icc lanfordForwardTrialLow lanfordForwardTrialHigh
  let P := fun (n : ℕ) (t : ℝ) => (lanfordWeightedReturn^[n]) (Ψ t)
  have hCont (n : ℕ) (hn : n≤8) : ContinuousOn (P n) I := by
    induction n with
    | zero => exact hΨ
    | succ n ih =>
      intro t ht
      have hn' : n≤8 := (Nat.le_succ n).trans hn
      have hDom := lanfordUnweight_domain_of_weighted_dist (hPrefix t ht n hn').2.1
      have hC := (lanfordWeightedReturn_hasFDerivAt hDom).continuousAt
      have hcc : ContinuousWithinAt (lanfordWeightedReturn ∘ P n) I t :=
        ContinuousAt.comp_continuousWithinAt (f:=P n) (x:=t) hC (ih hn' t ht)
      simpa only [P,Function.comp_def,Function.iterate_succ_apply'] using hcc
  refine ⟨Ψ,hΨ,hCont 8 le_rfl,fun s hs => ⟨?_,fun n hn => (hPrefix s hs n hn).2.2,?_⟩⟩
  · have h := (Rat.cast_le (K:=ℝ)).2 (lanford_prefix_budget_le 8 le_rfl)
    have h' : (lanfordPrefixBudget 8:ℝ)≤(3:ℝ)/10^16 := by
      norm_num at h ⊢
      exact h
    exact (hPrefix s hs 8 le_rfl).1.trans h'
  · intro n hn y hy
    change lanfordRealCoeffMap (P (n+1) s) y=normalizedRealReturn (lanfordRealCoeffMap (P n s)) y
    have hD := lanfordUnweight_domain_of_weighted_dist (hPrefix s hs n hn.le).2.1
    simpa only [P,Function.iterate_succ_apply'] using
      lanfordWeightedReturn_real_intertwines hD (abs_le.mpr hy)

#print axioms lanford_tight_center_margin
#print axioms lanford_tight_center_return_residual
#print axioms lanford_return_quadratic_on_ball
#print axioms lanford_trial_line_step
#print axioms exists_lanford_forward_prefix_eight
#print axioms exists_lanford_forward_input_eight

end
end FeigenbaumTangency
