import Witness.LanfordQuantitativeInversePhase
import Witness.LanfordDepth32PhaseVerification

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section
open LanfordGrid

def LanfordCertifiedPhaseGraph.seedCoord {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (s : ℝ) : ℝ := lanfordDepth32Input s * g.ell trialVector

def LanfordCertifiedPhaseGraph.seed {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (s : ℝ) : WienerCoeffs := g.Γ (g.seedCoord s)

def LanfordCertifiedPhaseGraph.orbit {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (n : ℕ) (s : ℝ) : WienerCoeffs :=
  (lanfordWeightedReturn^[n]) (g.seed s)

/-- The phase has the correct sign on the entire inverse domain,
even when its local quadratic constant is not explicitly bounded. -/
theorem LanfordCertifiedPhaseGraph.phase_neg {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) {x : ℝ}
    (hx : |x|≤lanfordPhaseRadius) (hx0 : x<0) : g.κ x<0 := by
  let q := (g.lam-1/100)⁻¹
  have hRate := g.lam_lower
  have hbase : 1<g.lam-1/100 := by linarith only [hRate]
  have hq0 : 0≤q := inv_nonneg.mpr (zero_lt_one.trans hbase).le
  have hq1 : q<1 := (inv_lt_one₀ (zero_lt_one.trans hbase)).2 hbase
  have hSize (m : ℕ) : |(g.b^[m]) x|≤q^m*|x| := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hy := ih.trans ((mul_le_of_le_one_left (abs_nonneg x)
        (pow_le_one₀ hq0 hq1.le)).trans hx)
      rw [Function.iterate_succ_apply']
      exact ((g.inverse_size _ hy).trans (mul_le_mul_of_nonneg_left ih hq0)).trans_eq
        (by rw [pow_succ]; ring)
  have hIn (m : ℕ) : |(g.b^[m]) x|≤lanfordPhaseRadius :=
    (hSize m).trans ((mul_le_of_le_one_left (abs_nonneg x)
      (pow_le_one₀ hq0 hq1.le)).trans hx)
  have hNeg (m : ℕ) : (g.b^[m]) x<0 := by
    induction m with
    | zero => exact hx0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases mul_pos_iff.mp (g.inverse_sign _ (hIn m) ih.ne) with ⟨h,_⟩ | ⟨_,h⟩
      · exact (not_lt_of_ge ih.le h).elim
      · exact h
  by_contra hnx
  have hPhase (m : ℕ) : 0≤g.κ ((g.b^[m]) x) := by
    induction m with
    | zero => exact le_of_not_gt hnx
    | succ m ih =>
      rw [Function.iterate_succ_apply',g.phase_scale _ (hIn m)]
      exact mul_nonneg (inv_nonneg.mpr (by linarith only [hRate])) ih
  have hLim : Tendsto (fun m : ℕ => q^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq0])
  have hLim' : Tendsto (fun m : ℕ => g.K*(q^m*|x|)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (hLim.mul_const |x|).const_mul g.K
  obtain ⟨m,hm⟩ := (hLim'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
  have hSmall := (mul_le_mul_of_nonneg_left (hSize m) g.K_nonneg).trans hm.le
  let y := (g.b^[m]) x
  have hN : y<0 := hNeg m
  have hQ := g.phase_quad _ (hIn m)
  have hh := mul_le_mul_of_nonneg_right hSmall (abs_nonneg y)
  change g.K*|y| *|y|≤1/2*|y| at hh
  rw [mul_assoc,←pow_two,sq_abs,abs_of_neg hN] at hh
  have hQ' : g.κ y-y≤g.K*y^2 := (abs_le.mp hQ).2
  linarith only [hQ',hh,hPhase m,hN]

private theorem norm_trial_sub_origin : ‖trialVector-wienerOriginUnit‖≤(1:ℝ)/3 := by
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

/-- The exact seed and its line error extend across the whole inward
parameter interval, including the zero coordinate. -/
theorem LanfordCertifiedPhaseGraph.extended_seed_preparation {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) :
    let J := Icc (0:ℝ) (5/12)
    ContinuousOn g.seed J ∧
    ∀ s∈J, |g.seedCoord s|≤lanfordPhaseRadius ∧
      (0<s → g.seedCoord s<0 ∧ g.κ (g.seedCoord s)<0) ∧
      ‖g.seed s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35 := by
  have hμ := trialLambda_bounds
  obtain ⟨hLow,hUp,_,hVec⟩ := lanford_eigen_residual_to_expanding_component g.left_unit g.left_e
    g.left_norm g.e_norm g.right_eigen g.left_eigen g.stable norm_trial_sub_origin
    (by linarith only [hμ.1]) (exact_fixed_point_eigen_residual hp hNewton)
  have hEllPos : 0<g.ell trialVector := by linarith only [hLow]
  have hInput (s : ℝ) (hs : s∈Icc (0:ℝ) (5/12)) :
      |g.seedCoord s|≤((4:ℝ)/3)*((16:ℝ)/10^22) := by
    rw [LanfordCertifiedPhaseGraph.seedCoord,abs_mul,abs_of_pos hEllPos,mul_comm]
    exact mul_le_mul hUp (lanfordDepth32_input_bound_extended s hs) (abs_nonneg _) (by norm_num)
  have hSmall (s : ℝ) (hs : s∈Icc (0:ℝ) (5/12)) :
      |g.seedCoord s|≤lanfordPhaseRadius :=
    (hInput s hs).trans (by rw [lanfordPhaseRadius_eq]; norm_num)
  have hNegative (s : ℝ) (hs0 : 0<s) : g.seedCoord s<0 := by
    have ha : 0<trialLambda := by linarith only [hμ.1]
    dsimp only [LanfordCertifiedPhaseGraph.seedCoord,lanfordDepth32Input]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by positivity) (pow_pos ha _))) hEllPos
  have hΨ : ContinuousOn g.seed (Icc (0:ℝ) (5/12)) := by
    have hc : Continuous (fun s => g.seedCoord s) := by
      unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
      exact (((continuous_const.mul continuous_id).div_const _).neg).mul_const _
    exact g.continuousOn.comp hc.continuousOn (fun s hs => by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hSmall s hs)
  have hSeed (s : ℝ) (hs : s∈Icc (0:ℝ) (5/12)) :
      ‖g.seed s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35 := by
    let t := lanfordDepth32Input s
    have hQuad := g.quadratic (g.seedCoord s) (hSmall s hs)
    have hErr := deepCenter_fixed_point_enclosure hp hNewton
    have hLine : (p+g.seedCoord s • g.e)-lanfordDeepLine t=
        (p-deepWeightedCenter)-t • (trialVector-g.ell trialVector • g.e) := by
      dsimp only [LanfordCertifiedPhaseGraph.seedCoord,lanfordDeepLine,t]
      rw [smul_sub,smul_smul]
      abel
    have hh := norm_sub_le_norm_sub_add_norm_sub (g.seed s) (p+g.seedCoord s • g.e) (lanfordDeepLine t)
    rw [hLine] at hh
    have hA := norm_sub_le (p-deepWeightedCenter) (t • (trialVector-g.ell trialVector • g.e))
    rw [norm_smul,Real.norm_eq_abs] at hA
    have hS := pow_le_pow_left₀ (abs_nonneg _) (hInput s hs) 2
    rw [sq_abs] at hS
    have hQ := mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ)≤446250000)
    have hV := mul_le_mul (lanfordDepth32_input_bound_extended s hs) hVec (norm_nonneg _) (by norm_num)
    have hQuad' : ‖g.seed s-(p+g.seedCoord s • g.e)‖≤_ := hQuad.trans hQ
    linarith only [hh,hQuad',hA,hErr,hV]
  exact ⟨hΨ,fun s hs => ⟨hSmall s hs,fun h => ⟨hNegative s h,g.phase_neg (hSmall s hs)
    (hNegative s h)⟩,hSeed s hs⟩⟩

/-- The extended estimate restricted to the original inward interval. -/
theorem LanfordCertifiedPhaseGraph.broad_seed_preparation {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) :
    let J := Icc (0:ℝ) lanfordDepth32High
    ContinuousOn g.seed J ∧
    ∀ s∈J, |g.seedCoord s|≤lanfordPhaseRadius ∧
      (0<s → g.seedCoord s<0 ∧ g.κ (g.seedCoord s)<0) ∧
      ‖g.seed s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35 := by
  have hS : Icc (0:ℝ) lanfordDepth32High ⊆ Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc_right (by norm_num [lanfordDepth32High])
  obtain ⟨hC,hB⟩ := g.extended_seed_preparation hp hNewton
  exact ⟨hC.mono hS, fun s hs => hB s (hS hs)⟩

/-- The checked depth-32 signs for the seed actually furnished with
inverse-phase data. This is the same rational trial bracket as before. -/
theorem lanford_phase_certified_depth32_bracket {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (g : LanfordCertifiedPhaseGraph p) :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    (∀ s∈I, |g.seedCoord s|≤lanfordPhaseRadius ∧ g.seedCoord s<0 ∧ g.κ (g.seedCoord s)<0) ∧
    (ContinuousOn (fun s => lanfordRealCoeffMap (g.orbit 32 s) 1) I) ∧
    (∀ s∈I, ∀ n<32, lanfordRealCoeffMap (g.orbit n s) 1<0) ∧
    lanfordRealCoeffMap (g.orbit 32 lanfordDepth32Low) 1≤ -(1:ℝ)/10^8 ∧
    (1:ℝ)/10^8≤lanfordRealCoeffMap (g.orbit 32 lanfordDepth32High) 1 ∧
    (∀ s∈I, ∀ n≤32, EqOn (lanfordRealCoeffMap (g.orbit n s))
      ((normalizedRealReturn^[n]) (lanfordRealCoeffMap (g.seed s))) (Icc (-1:ℝ) 1)) ∧
    ∀ s∈I, ∀ n<32, StrictOldReturnWindow (lanfordRealCoeffMap (g.orbit n s)) ∧
      EqOn (normalizedRealReturn (lanfordRealCoeffMap (g.orbit n s)))
        (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1) := by
  have ⟨hCont,hB⟩ := g.broad_seed_preparation hp hNewton
  have hSub : Icc lanfordDepth32Low lanfordDepth32High ⊆ Icc (0:ℝ) lanfordDepth32High :=
    Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
  refine ⟨?_,lanford_depth32_verify_given_seed g.seed (hCont.mono hSub)
    (fun s hs => (hB s (hSub hs)).2.2)⟩
  intro s hs
  have h := hB s (hSub hs)
  have hpos : 0<s := (by norm_num [lanfordDepth32Low] : 0<lanfordDepth32Low).trans_le hs.1
  exact ⟨h.1,h.2.1 hpos⟩

#print axioms LanfordCertifiedPhaseGraph.phase_neg
#print axioms LanfordCertifiedPhaseGraph.extended_seed_preparation
#print axioms LanfordCertifiedPhaseGraph.broad_seed_preparation
#print axioms lanford_phase_certified_depth32_bracket

end
end FeigenbaumTangency
