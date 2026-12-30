import Witness.LanfordDeepSeed

namespace FeigenbaumTangency
open Set Function
noncomputable section
open LanfordGrid

def lanfordDeepLineBudget (T : ℝ) : ℝ :=
  (4:ℝ)/10^37+(3:ℝ)/10^19*T+200000*T^2

/-- A single residual for the rational trial line, with all terms
measured against the infinite return. -/
theorem lanford_deep_trial_line_step {t T : ℝ} (ht : |t| ≤ T) (hT : T≤(1:ℝ)/100000) :
    ‖lanfordWeightedReturn (lanfordDeepLine t)-lanfordDeepLine (trialLambda*t)‖≤
      lanfordDeepLineBudget T := by
  let q := deepWeightedCenter
  let v := trialVector
  let A := lanfordReturnDerivative q
  let y := lanfordDeepLine t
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
    have hc : ‖q-lanfordWeightedCenter‖≤(6:ℝ)/100000 := deepCenter_margin
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    linarith only [h,hz',hDistLe,hT,hc]
  have hQ := lanford_return_quadratic_on_ball hBall
  have hQ' : ‖lanfordWeightedReturn y-lanfordWeightedReturn q-A (y-q)‖ ≤ 200000*T^2 := by
    have hSq := pow_le_pow_left₀ (norm_nonneg (y-q)) hDistLe 2
    have h := mul_le_mul_of_nonneg_left hSq (by norm_num : (0:ℝ) ≤ 150000)
    exact (hQ.trans h).trans (by nlinarith only [sq_nonneg T])
  have hC : ‖lanfordWeightedReturn q-q‖≤(4:ℝ)/10^37 := deepCenter_return_residual
  have hEig : ‖t • (A v-trialLambda • v)‖≤((3:ℝ)/10^19)*T := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm |t|]
    exact mul_le_mul deepCenter_tangent_residual ht (abs_nonneg _) (by positivity)
  have hForm : lanfordWeightedReturn y-lanfordDeepLine (trialLambda*t)=
      (lanfordWeightedReturn y-lanfordWeightedReturn q-A (y-q))+
      (lanfordWeightedReturn q-q)+t • (A v-trialLambda • v) := by
    dsimp only [y,lanfordDeepLine,q,v] at *
    change _=_+(lanfordWeightedReturn deepWeightedCenter-deepWeightedCenter)+_
    have hy : deepWeightedCenter+t • trialVector-deepWeightedCenter=t • trialVector :=
      add_sub_cancel_left _ _
    rw [hy,map_smul,smul_sub,smul_smul,mul_comm t trialLambda]
    abel
  rw [hForm]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hQ' hC))
    hEig)).trans_eq (by unfold lanfordDeepLineBudget; ring)

/-- Upper bound for the magnitude of the line parameter at each step. -/
def lanfordDeepPrefixParameter (n : ℕ) : ℚ := (16:ℚ)/10^22*((47:ℚ)/10)^n

/-- Rational prefix budgets; evaluation does not use a numerical
approximation of the curve or of a nonlinear iterate. -/
def lanfordDeepPrefixBudget : ℕ→ℚ
  | 0 => (206:ℚ)/10^35
  | n+1 => 6*lanfordDeepPrefixBudget n+(4:ℚ)/10^37+
      (3:ℚ)/10^19*lanfordDeepPrefixParameter n+200000*lanfordDeepPrefixParameter n^2

theorem lanford_deep_prefix_parameter_le (n : ℕ) (hn : n ≤ 8) :
    lanfordDeepPrefixParameter n≤(39:ℚ)/10^17 := by
  interval_cases n <;> decide +kernel

theorem lanford_deep_prefix_budget_le (n : ℕ) (hn : n ≤ 8) :
    lanfordDeepPrefixBudget n≤(53:ℚ)/10^28 := by
  interval_cases n <;> decide +kernel

theorem lanford_deep_prefix_budget_nonneg (n : ℕ) : 0 ≤ lanfordDeepPrefixBudget n := by
  induction n with
  | zero => norm_num [lanfordDeepPrefixBudget]
  | succ n ih =>
    have h : 0 ≤ lanfordDeepPrefixParameter n := by unfold lanfordDeepPrefixParameter; positivity
    unfold lanfordDeepPrefixBudget
    positivity

theorem lanford_deep_prefix_lambda_parameter (s : ℝ) (hs : s∈Icc lanfordDepth32Low lanfordDepth32High)
    (n : ℕ) : |trialLambda^n*lanfordDepth32Input s|≤(lanfordDeepPrefixParameter n:ℝ) := by
  have hL : 0≤trialLambda := by linarith only [trialLambda_bounds.1]
  have hU : trialLambda≤(47:ℝ)/10 := by linarith only [trialLambda_bounds.2]
  rw [abs_mul,abs_of_nonneg (pow_nonneg hL _)]
  rw [lanfordDeepPrefixParameter]
  push_cast
  rw [mul_comm ((16:ℝ)/10^22)]
  exact mul_le_mul (pow_le_pow_left₀ hL hU _) (lanfordDepth32_input_bound s hs)
    (abs_nonneg _) (by positivity)

/-- Actual forward iterates through step eight, uniformly for the full
trial bracket, with no numerical orbit residuals as hypotheses. -/
theorem exists_lanford_deep_forward_prefix_eight :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧ ∀ s∈I, ∀ n ≤ 8,
      let u := (lanfordWeightedReturn^[n]) (Ψ s)
      ‖u-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤(lanfordDeepPrefixBudget n:ℝ) ∧
      u∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap u 1≤ -(399:ℝ)/1000 := by
  obtain ⟨Ψ,hΨ,hInit⟩ := exists_lanford_depth32_seed
  refine ⟨Ψ,hΨ,fun s hs => ?_⟩
  let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
  let c := fun n : ℕ => lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)
  have hQ : ‖deepWeightedCenter-lanfordWeightedCenter‖≤(6:ℝ)/100000 := deepCenter_margin
  have hCenter (n : ℕ) (hn : n ≤ 8) :
      Metric.closedBall (c n) (lanfordDeepPrefixBudget n:ℝ) ⊆
        Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
    intro z hz
    have ht := lanford_deep_prefix_lambda_parameter s hs n
    have hMax : (lanfordDeepPrefixParameter n:ℝ)≤(39:ℝ)/10^17 := by
      have hh := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_parameter_le n hn)
      norm_num at hh ⊢
      exact hh
    have hr : (lanfordDeepPrefixBudget n:ℝ)≤(53:ℝ)/10^28 := by
      have hh := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_budget_le n hn)
      norm_num at hh ⊢
      exact hh
    have hz' : ‖z-c n‖≤(lanfordDeepPrefixBudget n:ℝ) := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have hc : ‖c n-deepWeightedCenter‖≤((39:ℝ)/10^17)*((115:ℝ)/100) := by
      change ‖deepWeightedCenter+(trialLambda^n*lanfordDepth32Input s) • trialVector-deepWeightedCenter‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ht.trans hMax) trialVector_norm (norm_nonneg _) (by positivity)
    have h₁ := dist_triangle z (c n) deepWeightedCenter
    have h₂ := dist_triangle z deepWeightedCenter lanfordWeightedCenter
    simp only [dist_eq_norm] at h₁ h₂
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    linarith only [h₁,h₂,hz',hc,hr,hQ]
  have hErr (n : ℕ) (hn : n ≤ 8) : ‖u n-c n‖≤(lanfordDeepPrefixBudget n:ℝ) := by
    induction n with
    | zero =>
      simpa only [u,c,lanfordDeepPrefixBudget,iterate_zero_apply,pow_zero,one_mul,
        Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (hInit s hs).2
    | succ n ih =>
      have hn' : n ≤ 8 := (Nat.le_succ n).trans hn
      have hT : (lanfordDeepPrefixParameter n:ℝ)≤(1:ℝ)/100000 := by
        have ht : (lanfordDeepPrefixParameter n:ℝ)≤(39:ℝ)/10^17 := by
          have hh := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_parameter_le n hn')
          norm_num at hh ⊢
          exact hh
        exact ht.trans (by norm_num)
      have hstep := lanford_deep_trial_line_step (lanford_deep_prefix_lambda_parameter s hs n) hT
      have hMul : trialLambda*(trialLambda^n*lanfordDepth32Input s)=
          trialLambda^(n+1)*lanfordDepth32Input s := by rw [pow_succ]; ring
      rw [hMul] at hstep
      have hstep' : ‖lanfordWeightedReturn (c n)-c (n+1)‖≤
          lanfordDeepLineBudget (lanfordDeepPrefixParameter n:ℝ) := hstep
      have hS : LanfordForwardStep (c n) (c (n+1)) (lanfordDeepPrefixBudget n:ℝ)
          (lanfordDeepPrefixBudget (n+1):ℝ) 6 (lanfordDeepLineBudget (lanfordDeepPrefixParameter n:ℝ)) := by
        refine ⟨fun q hq => (lanfordUnweight_domain_of_weighted_dist (hCenter n hn' hq)).forwardDomain,
          ?_,hstep',?_,by norm_num⟩
        · intro q hq
          rw [(lanfordWeightedReturn_hasFDerivAt (lanfordUnweight_domain_of_weighted_dist
            (hCenter n hn' hq))).fderiv]
          exact lanfordReturn_derivative_norm_le_six (hCenter n hn' hq)
        · unfold lanfordDeepLineBudget
          rw [lanfordDeepPrefixBudget]
          push_cast
          linarith only []
      change ‖(lanfordWeightedReturn^[n+1]) (Ψ s)-c (n+1)‖≤(lanfordDeepPrefixBudget (n+1):ℝ)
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
theorem exists_lanford_deep_forward_input_eight :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧
      ContinuousOn (fun s => (lanfordWeightedReturn^[8]) (Ψ s)) I ∧
      ∀ s∈I,
        let u := fun n : ℕ => (lanfordWeightedReturn^[n]) (Ψ s)
        ‖u 8-lanfordDeepLine (trialLambda^8*lanfordDepth32Input s)‖≤(53:ℝ)/10^28 ∧
        (∀ n≤8, lanfordRealCoeffMap (u n) 1≤ -(399:ℝ)/1000) ∧
        ∀ n<8, EqOn (lanfordRealCoeffMap (u (n+1)))
          (normalizedRealReturn (lanfordRealCoeffMap (u n))) (Icc (-1:ℝ) 1) := by
  obtain ⟨Ψ,hΨ,hPrefix⟩ := exists_lanford_deep_forward_prefix_eight
  let I := Icc lanfordDepth32Low lanfordDepth32High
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
  · have h := (Rat.cast_le (K:=ℝ)).2 (lanford_deep_prefix_budget_le 8 le_rfl)
    have h' : (lanfordDeepPrefixBudget 8:ℝ)≤(53:ℝ)/10^28 := by
      norm_num at h ⊢
      exact h
    exact (hPrefix s hs 8 le_rfl).1.trans h'
  · intro n hn y hy
    change lanfordRealCoeffMap (P (n+1) s) y=normalizedRealReturn (lanfordRealCoeffMap (P n s)) y
    have hD := lanfordUnweight_domain_of_weighted_dist (hPrefix s hs n hn.le).2.1
    simpa only [P,Function.iterate_succ_apply'] using
      lanfordWeightedReturn_real_intertwines hD (abs_le.mpr hy)

def lanfordDepth32Mid : ℝ := (4140379991:ℝ)/10^10

theorem lanford_deep_step_eight_midpoint_line (s : ℝ)
    (hs : s∈Icc lanfordDepth32Low lanfordDepth32High) :
    ‖lanfordDeepLine (trialLambda^8*lanfordDepth32Input s)-
      lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid)‖≤(1499:ℝ)/10^26 := by
  have hμ : 0<trialLambda := by linarith only [trialLambda_bounds.1]
  have hP : trialLambda^32=trialLambda^8*trialLambda^24 := by
    rw [←pow_add]
  have heq : trialLambda^8*lanfordDepth32Input s-
      trialLambda^8*lanfordDepth32Input lanfordDepth32Mid=
      -(10*(s-lanfordDepth32Mid)/trialLambda^24) := by
    unfold lanfordDepth32Input
    rw [hP]
    field_simp [hμ.ne']; ring
  have hw : |s-lanfordDepth32Mid|≤(15:ℝ)/10^9 := by
    apply abs_le.mpr
    have ha := hs.1
    have hb := hs.2
    norm_num [lanfordDepth32Low,lanfordDepth32High] at ha hb
    unfold lanfordDepth32Mid
    constructor <;> linarith only [ha,hb]
  have hn := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4669201609102/10^12)
    trialLambda_bounds.1 24
  have hz := mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤1499/10^26)
  rw [lanfordDeepLine,lanfordDeepLine,add_sub_add_left_eq_sub,←sub_smul,norm_smul,
    Real.norm_eq_abs,heq,abs_neg,abs_div,abs_of_pos (pow_pos hμ 24),abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  calc
    (10*|s-lanfordDepth32Mid|/trialLambda^24)*‖trialVector‖ ≤
      (10*((15:ℝ)/10^9)/trialLambda^24)*((115:ℝ)/100) :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num))
        (pow_pos hμ 24).le) trialVector_norm (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (pow_pos hμ 24)).2
      exact (show (10*((15:ℝ)/10^9))*((115:ℝ)/100)≤
        (1499:ℝ)/10^26*(((4669201609102:ℝ)/10^12)^24) by norm_num).trans hz

/-- Step eight fits in one small midpoint ball uniformly over the whole
narrow bracket. The sharper per-parameter estimate is retained for the
two endpoint trajectories. -/
theorem exists_lanford_deep_midpoint_input_eight :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧
      ContinuousOn (fun s => (lanfordWeightedReturn^[8]) (Ψ s)) I ∧
      ∀ s∈I,
        let u := (lanfordWeightedReturn^[8]) (Ψ s)
        ‖u-lanfordDeepLine (trialLambda^8*lanfordDepth32Input s)‖≤(53:ℝ)/10^28 ∧
        ‖u-lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid)‖≤(15:ℝ)/10^24 := by
  obtain ⟨Ψ,hΨ,hC,hU⟩ := exists_lanford_deep_forward_input_eight
  refine ⟨Ψ,hΨ,hC,fun s hs => ⟨(hU s hs).1,?_⟩⟩
  have hh := norm_sub_le_norm_sub_add_norm_sub ((lanfordWeightedReturn^[8]) (Ψ s))
    (lanfordDeepLine (trialLambda^8*lanfordDepth32Input s))
    (lanfordDeepLine (trialLambda^8*lanfordDepth32Input lanfordDepth32Mid))
  have hl := lanford_deep_step_eight_midpoint_line s hs
  linarith only [hh,hl,(hU s hs).1]

#print axioms lanford_deep_trial_line_step
#print axioms exists_lanford_deep_forward_prefix_eight
#print axioms exists_lanford_deep_forward_input_eight
#print axioms lanford_deep_step_eight_midpoint_line
#print axioms exists_lanford_deep_midpoint_input_eight

end
end FeigenbaumTangency
