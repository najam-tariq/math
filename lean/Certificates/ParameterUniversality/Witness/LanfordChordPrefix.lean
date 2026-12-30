import Witness.LanfordReturnChords
import Witness.LanfordDepth32PhaseBracket

namespace FeigenbaumTangency
open Set Function
open scoped Topology
noncomputable section
open LanfordGrid

private theorem trial_origin_difference : ‖trialVector-wienerOriginUnit‖≤(1:ℝ)/3 := by
  have h₀ : (trialVector-wienerOriginUnit) 0=0 := by
    simp only [lp.coeFn_sub,Pi.sub_apply,wienerOriginUnit,wienerMonomial_apply,if_true,
      trialVector_head,sub_self]
  have ht : (∑' n, |(trialVector-wienerOriginUnit) (n+1)|)=(∑' n, |trialVector (n+1)|) := by
    apply tsum_congr
    intro n
    simp only [lp.coeFn_sub,Pi.sub_apply,wienerOriginUnit,wienerMonomial_apply,
      if_neg (Nat.succ_ne_zero n),sub_zero]
  have hn := trialVector_norm
  rw [wiener_norm_tail_eq trialVector,trialVector_head,abs_one] at hn
  rw [wiener_norm_tail_eq (trialVector-wienerOriginUnit),h₀,abs_zero,zero_add,ht]
  linarith only [hn]

def lanfordChordScale (n : ℕ) : ℝ := (-(10:ℝ)/trialLambda^32)*trialLambda^n

def lanfordChordDirection (n : ℕ) : WienerCoeffs := lanfordChordScale n • trialVector

def lanfordChordDistance (n : ℕ) : ℚ := (115:ℚ)/100*lanfordDeepPrefixParameter n+lanfordDeepPrefixBudget n

def lanfordChordResidual (n : ℕ) : ℚ :=
  ((4:ℚ)/10^21*((47:ℚ)/10)^n)*(150000*lanfordChordDistance n*((115:ℚ)/100)+(3:ℚ)/10^19)

def lanfordChordBudget : ℕ → ℚ
  | 0 => (6:ℚ)/10^33
  | n+1 => 6*lanfordChordBudget n+lanfordChordResidual n

theorem lanfordChordScale_abs (n : ℕ) : |lanfordChordScale n|≤(4:ℝ)/10^21*((47:ℝ)/10)^n := by
  have hμ : 0 < trialLambda := by linarith only [trialLambda_bounds.1]
  have hbound : (10:ℝ)/trialLambda^32≤(4:ℝ)/10^21 := by
    apply (div_le_iff₀ (pow_pos hμ _)).2
    have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4669201609102/10^12) trialLambda_bounds.1 32
    exact (by norm_num : (10:ℝ)≤(4:ℝ)/10^21*((4669201609102:ℝ)/10^12)^32).trans
      (mul_le_mul_of_nonneg_left hP (by norm_num))
  have hP := pow_le_pow_left₀ hμ.le (show trialLambda≤(47:ℝ)/10 by linarith only [trialLambda_bounds.2]) n
  rw [lanfordChordScale,abs_mul,abs_of_nonneg (pow_nonneg hμ.le _),abs_div,abs_neg,
    abs_of_pos (pow_pos hμ _),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
  exact mul_le_mul hbound hP (pow_nonneg hμ.le _) (by positivity)

theorem lanfordChordDirection_succ (n : ℕ) :
    lanfordChordDirection (n+1)=lanfordChordScale n • (trialLambda • trialVector) := by
  simp only [lanfordChordDirection,smul_smul,lanfordChordScale,pow_succ trialLambda n,mul_assoc]

/-- At the seed itself, the exact expanding graph differs from the
frozen trial direction by a small error per unit parameter difference. -/
theorem LanfordCertifiedPhaseGraph.seed_chord_extended {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p)
    {x y : ℝ} (hx : x∈Icc (0:ℝ) (5/12)) (hy : y∈Icc (0:ℝ) (5/12))
    (hxy : x < y) :
    ‖g.seed y-g.seed x-(y-x) • lanfordChordDirection 0‖≤((6:ℝ)/10^33)*(y-x) := by
  obtain ⟨hLow,hUp,_,hVec⟩ := lanford_eigen_residual_to_expanding_component g.left_unit g.left_e
    g.left_norm g.e_norm g.right_eigen g.left_eigen g.stable trial_origin_difference
    (by linarith only [trialLambda_bounds.1]) (exact_fixed_point_eigen_residual hp hN)
  let t := (y-x)*lanfordChordScale 0
  let w := g.ell trialVector
  have hw : 0 ≤ w := by dsimp only [w]; linarith only [hLow]
  have hW : |w|≤(4:ℝ)/3 := by simpa only [abs_of_nonneg hw] using hUp
  have hTx : |g.seedCoord x|≤((16:ℝ)/10^22)*((4:ℝ)/3) := by
    rw [LanfordCertifiedPhaseGraph.seedCoord,abs_mul]
    exact mul_le_mul (lanfordDepth32_input_bound_extended x hx) hW (abs_nonneg _) (by norm_num)
  have hTy : |g.seedCoord y|≤((16:ℝ)/10^22)*((4:ℝ)/3) := by
    rw [LanfordCertifiedPhaseGraph.seedCoord,abs_mul]
    exact mul_le_mul (lanfordDepth32_input_bound_extended y hy) hW (abs_nonneg _) (by norm_num)
  have hRx := ((g.extended_seed_preparation hp hN).2 x hx).1
  have hRy := ((g.extended_seed_preparation hp hN).2 y hy).1
  have hCoord : g.seedCoord y-g.seedCoord x=t*w := by
    dsimp only [LanfordCertifiedPhaseGraph.seedCoord,lanfordDepth32Input,t,w,lanfordChordScale,pow_zero,mul_one]
    ring
  have ht : |t|≤(4:ℝ)/10^21*(y-x) := by
    have h0 := lanfordChordScale_abs 0
    rw [pow_zero,mul_one] at h0
    rw [show t=(y-x)*lanfordChordScale 0 from rfl,abs_mul,abs_of_pos (sub_pos.mpr hxy),mul_comm (y-x)]
    exact mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hxy.le)
  have hCh := g.chord_quad _ _ hRy hRx
  change ‖g.seed y-g.seed x-(g.seedCoord y-g.seedCoord x) • g.e‖ ≤ _ at hCh
  rw [hCoord,abs_mul] at hCh
  have hCh' : ‖g.seed y-g.seed x-(t*w) • g.e‖≤
      (446250000*((16:ℝ)/10^22)*((4:ℝ)/3)*((4:ℝ)/3)) * |t| := by
    refine hCh.trans ?_
    have hM := max_le hTy hTx
    have ha := mul_le_mul_of_nonneg_left hW (abs_nonneg t)
    have hb := mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 446250000)
    calc
      _ ≤ (446250000*((16:ℝ)/10^22*(4/3)))*(|t| *(4/3)) :=
        mul_le_mul hb ha (by positivity) (by positivity)
      _ = _ := by ring
  have hVec' : ‖w • g.e-trialVector‖≤(4:ℝ)/10^19 := by
    rw [norm_sub_rev]
    exact hVec.trans (by norm_num)
  have hDiff : (t*w) • g.e-(y-x) • lanfordChordDirection 0=t • (w • g.e-trialVector) := by
    rw [smul_sub,smul_smul,lanfordChordDirection,smul_smul]
  have hCombine := norm_sub_le_norm_sub_add_norm_sub (g.seed y-g.seed x)
    ((t*w) • g.e) ((y-x) • lanfordChordDirection 0)
  rw [hDiff,norm_smul,Real.norm_eq_abs] at hCombine
  have hFac := mul_le_mul_of_nonneg_left hVec' (abs_nonneg t)
  refine hCombine.trans ((add_le_add hCh' hFac).trans ?_)
  have hC : (446250000*((16:ℝ)/10^22)*((4:ℝ)/3)*((4:ℝ)/3)+(4:ℝ)/10^19) ≥ 0 := by norm_num
  calc
    _ = _*|t| := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht hC).trans ?_
  have hh : (446250000*((16:ℝ)/10^22)*((4:ℝ)/3)*((4:ℝ)/3)+(4:ℝ)/10^19)*
      ((4:ℝ)/10^21)≤(6:ℝ)/10^33 := by norm_num
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxy.le)

theorem lanford_prefix_twenty {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    ∀ s∈Icc (0:ℝ) (5/12), ∀ n ≤ 20,
      ‖g.orbit n s-lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)‖≤(lanfordDeepPrefixBudget n:ℝ) ∧
      g.orbit n s∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordRealCoeffMap (g.orbit n s) 1≤ -(399:ℝ)/1000 := by
  apply lanford_depth32_prefix_with_budgets_extended g.seed Subset.rfl
    (P:=(5:ℝ)/10^8) (E:=(3:ℝ)/10^11) ?_ ?_ (by norm_num) (by norm_num)
    (fun s hs => ((g.extended_seed_preparation hp hN).2 s hs).2.2)
  · intro n hn
    have hp : lanfordDeepPrefixParameter n≤(5:ℚ)/10^8 := by interval_cases n <;> decide +kernel
    have h := (Rat.cast_le (K:=ℝ)).2 hp
    norm_num at h ⊢
    exact h
  · intro n hn
    have he : lanfordDeepPrefixBudget n≤(3:ℚ)/10^11 := by interval_cases n <;> decide +kernel
    have h := (Rat.cast_le (K:=ℝ)).2 he
    norm_num at h ⊢
    exact h

/-- Analytic direction transport through return twenty does not need
any finite Horner replay on that prefix. -/
theorem LanfordCertifiedPhaseGraph.prefix_twenty_chord_extended {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {x y : ℝ}
    (hx : x∈Icc (0:ℝ) (5/12)) (hy : y∈Icc (0:ℝ) (5/12)) (hxy : x < y) :
    ∀ n ≤ 20, ‖g.orbit n y-g.orbit n x-(y-x) • lanfordChordDirection n‖≤
      (lanfordChordBudget n:ℝ)*(y-x) := by
  let c := deepWeightedCenter
  let r := fun j => (lanfordChordDistance j:ℝ)
  have hBall (n : ℕ) (hn : n ≤ 20) :
      Metric.closedBall c (r n) ⊆ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
    intro q hq
    have hR : (lanfordChordDistance n:ℚ)≤(1:ℚ)/1000000 := by interval_cases n <;> decide +kernel
    have hR' := (Rat.cast_le (K:=ℝ)).2 hR
    norm_num at hR'
    have hQc := (Metric.mem_closedBall.mp hq).trans hR'
    have hcd := deepCenter_margin
    have hD := dist_triangle q c lanfordWeightedCenter
    rw [dist_eq_norm c] at hD
    exact Metric.mem_closedBall.mpr (by linarith only [hD,hQc,hcd])
  have hIn (n : ℕ) (hn : n ≤ 20) (s : ℝ) (hs : s∈Icc (0:ℝ) (5/12)) :
      g.orbit n s∈Metric.closedBall c (r n) := by
    have hP := (lanford_prefix_twenty g hp hN s hs n hn).1
    have ht := lanford_deep_prefix_parameter_extended s hs n
    have hB := norm_sub_le_norm_sub_add_norm_sub (g.orbit n s)
      (lanfordDeepLine (trialLambda^n*lanfordDepth32Input s)) c
    unfold lanfordDeepLine at hB
    dsimp only [c] at hB ⊢
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hB
    have hL := mul_le_mul ht trialVector_norm (norm_nonneg _) ((abs_nonneg _).trans ht)
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    unfold r lanfordChordDistance
    push_cast
    unfold lanfordDeepLine at hP
    linarith only [hB,hL,hP]
  intro n hn
  induction n with
  | zero => simpa only [LanfordCertifiedPhaseGraph.orbit,iterate_zero_apply,lanfordChordBudget,
      Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using g.seed_chord_extended hp hN hx hy hxy
  | succ n ih =>
    have hn' := (Nat.le_succ n).trans hn
    have hDom (q : WienerCoeffs) (hq : q∈Metric.closedBall c (r n)) :=
      lanfordUnweight_domain_of_weighted_dist (hBall n hn' hq)
    have hOp (q : WienerCoeffs) (hq : q∈Metric.closedBall c (r n)) :
        ‖fderiv ℝ lanfordWeightedReturn q‖ ≤ 6 := by
      rw [(lanfordWeightedReturn_hasFDerivAt (hDom q hq)).fderiv]
      exact lanfordReturn_derivative_norm_le_six (hBall n hn' hq)
    have hDir (q : WienerCoeffs) (hq : q∈Metric.closedBall c (r n)) :
        ‖fderiv ℝ lanfordWeightedReturn q (lanfordChordDirection n)-lanfordChordDirection (n+1)‖≤
          (lanfordChordResidual n:ℝ) := by
      rw [(lanfordWeightedReturn_hasFDerivAt (hDom q hq)).fderiv,lanfordChordDirection_succ,
        lanfordChordDirection,map_smul,←smul_sub,norm_smul,Real.norm_eq_abs]
      have he := norm_sub_le_norm_sub_add_norm_sub (lanfordReturnDerivative q trialVector)
        (lanfordReturnDerivative deepWeightedCenter trialVector) (trialLambda • trialVector)
      have hM := lanfordReturnDerivative_variation_le (hBall n hn' hq) deepCenter_mem
      have hMr : ‖q-deepWeightedCenter‖ ≤ r n := by
        simpa only [c,Metric.mem_closedBall,dist_eq_norm] using hq
      have hV := (lanfordReturnDerivative q-lanfordReturnDerivative deepWeightedCenter).le_opNorm trialVector
      rw [ContinuousLinearMap.sub_apply] at hV
      have hV' := hV.trans (mul_le_mul (hM.trans (mul_le_mul_of_nonneg_left hMr (by norm_num)))
        trialVector_norm (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans hMr)))
      have hQ := he.trans (add_le_add hV' deepCenter_tangent_residual)
      have hR : 0 ≤ r n := by
        unfold r lanfordChordDistance
        push_cast
        exact add_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast
          (show 0 ≤ lanfordDeepPrefixParameter n by unfold lanfordDeepPrefixParameter; positivity)))
          (by exact_mod_cast lanford_deep_prefix_budget_nonneg n)
      refine (mul_le_mul (lanfordChordScale_abs n) hQ (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold lanfordChordResidual r
      push_cast
      rfl
    have h := lanford_return_chord_step (v:=lanfordChordDirection n) (v':=lanfordChordDirection (n+1))
      (fun q hq => (hDom q hq).forwardDomain) hOp hDir (hIn n hn' x hx) (hIn n hn' y hy)
      (by rw [abs_of_pos (sub_pos.mpr hxy)]; exact ih hn')
    change ‖(lanfordWeightedReturn^[n+1]) (g.seed y)-(lanfordWeightedReturn^[n+1]) (g.seed x)-
      (y-x) • lanfordChordDirection (n+1)‖ ≤ _
    simp only [iterate_succ_apply']
    refine h.trans_eq ?_
    rw [abs_of_pos (sub_pos.mpr hxy),lanfordChordBudget]
    push_cast
    rfl

theorem LanfordCertifiedPhaseGraph.seed_chord {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p)
    {x y : ℝ} (hx : x∈Icc (0:ℝ) lanfordDepth32High) (hy : y∈Icc (0:ℝ) lanfordDepth32High)
    (hxy : x < y) :
    ‖g.seed y-g.seed x-(y-x) • lanfordChordDirection 0‖≤((6:ℝ)/10^33)*(y-x) := by
  have hSub : Icc (0:ℝ) lanfordDepth32High ⊆ Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc_right (by norm_num [lanfordDepth32High])
  exact g.seed_chord_extended hp hN (hSub hx) (hSub hy) hxy

theorem LanfordCertifiedPhaseGraph.prefix_twenty_chord {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {x y : ℝ}
    (hx : x∈Icc (0:ℝ) lanfordDepth32High) (hy : y∈Icc (0:ℝ) lanfordDepth32High) (hxy : x < y) :
    ∀ n ≤ 20, ‖g.orbit n y-g.orbit n x-(y-x) • lanfordChordDirection n‖≤
      (lanfordChordBudget n:ℝ)*(y-x) := by
  have hSub : Icc (0:ℝ) lanfordDepth32High ⊆ Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc_right (by norm_num [lanfordDepth32High])
  exact g.prefix_twenty_chord_extended hp hN (hSub hx) (hSub hy) hxy

theorem lanfordChordBudget_twenty : lanfordChordBudget 20≤(7:ℚ)/10^11 := by decide +kernel

#print axioms LanfordCertifiedPhaseGraph.seed_chord_extended
#print axioms LanfordCertifiedPhaseGraph.prefix_twenty_chord_extended
#print axioms LanfordCertifiedPhaseGraph.seed_chord
#print axioms LanfordCertifiedPhaseGraph.prefix_twenty_chord
#print axioms lanfordChordBudget_twenty

end
end FeigenbaumTangency
