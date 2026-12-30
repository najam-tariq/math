import Witness.LanfordActualSignedDepth32
import Witness.LanfordCompactRealSuffix

namespace FeigenbaumTangency
open Set Filter Function
open LanfordGrid
open scoped Topology
noncomputable section

def lanfordTrialBracket : Set ℝ := Icc lanfordDepth32Low lanfordDepth32High

def LanfordCertifiedPhaseGraph.trialAmplitude {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (c s : ℝ) : ℝ :=
  Real.sqrt (g.κ (g.seedCoord s)/c)

theorem LanfordCertifiedPhaseGraph.trialAmplitude_spec {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {c : ℝ} (hc : c < 0) :
    ContinuousOn (g.trialAmplitude c) lanfordTrialBracket ∧
    StrictMonoOn (g.trialAmplitude c) lanfordTrialBracket ∧
    ∀ s ∈ lanfordTrialBracket, 0 < g.trialAmplitude c s ∧
      g.κ (g.seedCoord s)=c*(g.trialAmplitude c s)^2 := by
  have hBr := (lanford_phase_certified_depth32_bracket hp hNewton g).1
  have hsIn : MapsTo g.seedCoord lanfordTrialBracket (Icc (-lanfordPhaseRadius) lanfordPhaseRadius) :=
    fun s hs => abs_le.mp (hBr s hs).1
  have hLin : Continuous g.seedCoord := by
    unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
    exact (((continuous_const.mul continuous_id).div_const _).neg).mul_const _
  have hR (s : ℝ) (hs : s ∈ lanfordTrialBracket) : 0 < g.κ (g.seedCoord s)/c :=
    div_pos_of_neg_of_neg (hBr s hs).2.2 hc
  refine ⟨((g.phase_continuous.comp hLin.continuousOn hsIn).div_const c).sqrt,?_,fun s hs => ?_⟩
  · have huv := trialLambda_bounds
    have hEll : 0 < g.ell trialVector := by
      have hs : lanfordDepth32Low ∈ lanfordTrialBracket := left_mem_Icc.mpr (by
        norm_num [lanfordDepth32Low,lanfordDepth32High])
      have hNeg := (hBr lanfordDepth32Low hs).2.1
      have hInputNeg : lanfordDepth32Input lanfordDepth32Low < 0 := by
        unfold lanfordDepth32Input
        exact neg_lt_zero.mpr (div_pos (by norm_num [lanfordDepth32Low])
          (pow_pos (by linarith only [huv.1]) _))
      change lanfordDepth32Input lanfordDepth32Low * g.ell trialVector < 0 at hNeg
      rcases mul_neg_iff.mp hNeg with ⟨h,_⟩ | ⟨_,h⟩
      · exact (not_lt_of_ge hInputNeg.le h).elim
      · exact h
    intro s hs t ht hst
    have hSlope : g.seedCoord t < g.seedCoord s := by
      unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
      exact mul_lt_mul_of_pos_right (neg_lt_neg (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hst (by norm_num)) (pow_pos (by linarith only [huv.1]) _))) hEll
    have hK := g.phase_strictMono (hsIn ht) (hsIn hs) hSlope
    have hQ : g.κ (g.seedCoord s)/c < g.κ (g.seedCoord t)/c := by
      simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_right hK (inv_lt_zero.mpr hc)
    exact Real.sqrt_lt_sqrt (hR s hs).le hQ
  · refine ⟨Real.sqrt_pos.2 (hR s hs),?_⟩
    unfold LanfordCertifiedPhaseGraph.trialAmplitude
    rw [Real.sq_sqrt (hR s hs).le]
    field_simp [hc.ne]

/-- The upper endpoint of the next scaled trial interval is strictly
inside the lower endpoint of the current interval, in magnitude. -/
theorem LanfordCertifiedPhaseGraph.trial_amplitude_separated {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {c : ℝ} (hc : c < 0) :
    g.trialAmplitude c lanfordDepth32High*(Real.sqrt g.lam)⁻¹ <
      g.trialAmplitude c lanfordDepth32Low := by
  let L := g.seedCoord lanfordDepth32Low
  let H := g.seedCoord lanfordDepth32High
  let r := (Real.sqrt g.lam)⁻¹
  let AL := g.trialAmplitude c lanfordDepth32Low
  let AH := g.trialAmplitude c lanfordDepth32High
  have hord : lanfordDepth32Low ≤ lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hsL : lanfordDepth32Low ∈ lanfordTrialBracket := left_mem_Icc.mpr hord
  have hsH : lanfordDepth32High ∈ lanfordTrialBracket := right_mem_Icc.mpr hord
  have hB := (lanford_phase_certified_depth32_bracket hp hNewton g).1
  obtain ⟨hL,hLneg,_⟩ := hB _ hsL
  obtain ⟨hH,hHneg,_⟩ := hB _ hsH
  change L < 0 at hLneg
  change H < 0 at hHneg
  have hLo0 : 0 < lanfordDepth32Low := by norm_num [lanfordDepth32Low]
  have huv := trialLambda_bounds
  have hPow : trialLambda^32 ≠ 0 := pow_ne_zero _ (by linarith only [huv.1])
  have hRatio : H=(lanfordDepth32High/lanfordDepth32Low)*L := by
    dsimp only [H,L,LanfordCertifiedPhaseGraph.seedCoord,lanfordDepth32Input]
    field_simp [hLo0.ne',hPow]
  have hR : lanfordDepth32High/lanfordDepth32Low < 3 := by
    norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hGap : |H|/3 < |L| := by
    rw [abs_of_neg hHneg,abs_of_neg hLneg,hRatio]
    nlinarith only [mul_lt_mul_of_neg_right hR hLneg]
  have hg := g.lam_lower
  have hqA : 3 < g.lam-1/100 := by linarith only [hg]
  have hq : (g.lam-1/100)⁻¹ ≤ (1:ℝ)/3 := by
    have hqA0 : 0 < g.lam-1/100 := (by norm_num : (0:ℝ)<3).trans hqA
    simpa only [←one_div (3:ℝ)] using (inv_le_inv₀ hqA0 (by norm_num)).2 hqA.le
  have hbD : |g.b H| < |L| := (g.inverse_size H hH).trans_lt
    ((mul_le_mul_of_nonneg_right hq (abs_nonneg H)).trans_lt (by simpa [div_eq_inv_mul] using hGap))
  have hbL : L < g.b H := by
    have hh := (abs_lt.mp hbD).1
    rwa [abs_of_neg hLneg,neg_neg] at hh
  have hbR : |g.b H| ≤ lanfordPhaseRadius := hbD.le.trans hL
  have hphase := g.phase_strictMono (abs_le.mp hL) (abs_le.mp hbR) hbL
  obtain ⟨hAL,hAEL⟩ := (g.trialAmplitude_spec hp hNewton hc).2.2 _ hsL
  obtain ⟨hAH,hAEH⟩ := (g.trialAmplitude_spec hp hNewton hc).2.2 _ hsH
  rw [g.phase_scale _ hH,hAEL,hAEH] at hphase
  have hlam : 0 < g.lam := by linarith only [hg]
  have hr2 : r^2=g.lam⁻¹ := by dsimp only [r]; rw [inv_pow,Real.sq_sqrt hlam.le]
  change AH*r<AL
  by_contra! hOrd
  have hOrd2 := pow_le_pow_left₀ hAL.le hOrd 2
  rw [mul_pow,hr2] at hOrd2
  have hh := mul_le_mul_of_nonpos_left hOrd2 hc.le
  linarith only [hh,hphase]

theorem LanfordCertifiedPhaseGraph.inverse_iter_bound {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) {x : ℝ} (hx : |x| ≤ lanfordPhaseRadius) (m : ℕ) :
    |(g.b^[m]) x| ≤ ((g.lam-1/100)⁻¹)^m*|x| ∧ |(g.b^[m]) x| ≤ lanfordPhaseRadius := by
  let q := (g.lam-1/100)⁻¹
  have hRate := g.lam_lower
  have hqA : 1 < g.lam-1/100 := by linarith only [hRate]
  have hq : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hqA).le
  have hq' : q ≤ 1 := ((inv_lt_one₀ (zero_lt_one.trans hqA)).2 hqA).le
  induction m with
  | zero => exact ⟨by simp,hx⟩
  | succ m ih =>
    simp only [iterate_succ_apply']
    have hStep := ((g.inverse_size _ ih.2).trans (mul_le_mul_of_nonneg_left ih.1 hq)).trans_eq
      (show q*(q^m*|x|)=q^(m+1)*|x| by rw [pow_succ]; ring)
    exact ⟨hStep, hStep.trans ((mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ hq hq')).trans hx)⟩

/-- One inverse depth works on the entire trial interval. -/
theorem LanfordCertifiedPhaseGraph.small_trial_predecessors {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, ∀ s ∈ lanfordTrialBracket, |(g.b^[m]) (g.seedCoord s)| ≤ η ∧
      (g.b^[m]) (g.seedCoord s) < 0 := by
  let q := (g.lam-1/100)⁻¹
  have hRate := g.lam_lower
  have hqA : 1 < g.lam-1/100 := by linarith only [hRate]
  have hq : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hqA).le
  have hq' : q < 1 := (inv_lt_one₀ (zero_lt_one.trans hqA)).2 hqA
  have hT : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq])
  have hU : Tendsto (fun n : ℕ => q^n*lanfordPhaseRadius) atTop (𝓝 0) := by
    simpa only [zero_mul] using hT.mul_const lanfordPhaseRadius
  obtain ⟨m,hm⟩ := (hU.eventually (gt_mem_nhds hη)).exists
  refine ⟨m,fun s hs => ?_⟩
  obtain ⟨hx,hxNeg,_⟩ := (lanford_phase_certified_depth32_bracket hp hNewton g).1 s hs
  refine ⟨(g.inverse_iter_bound hx m).1.trans
    ((mul_le_mul_of_nonneg_left hx (pow_nonneg hq m)).trans hm.le),?_⟩
  exact ((g.negative_predecessors hx hxNeg).1 m).2

theorem LanfordCertifiedPhaseGraph.trial_predecessor_continuous {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (m : ℕ) :
    ContinuousOn (fun s => g.Γ ((g.b^[m]) (g.seedCoord s))) lanfordTrialBracket := by
  have hBr := (lanford_phase_certified_depth32_bracket hp hNewton g).1
  have hMaps : MapsTo g.b (Icc (-lanfordPhaseRadius) lanfordPhaseRadius)
      (Icc (-lanfordPhaseRadius) lanfordPhaseRadius) := fun s hs =>
    abs_le.mp (g.inverse_iter_bound (abs_le.mpr hs) 1).2
  have hLin : Continuous g.seedCoord := by
    unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
    exact (((continuous_const.mul continuous_id).div_const _).neg).mul_const _
  have hc := (g.inverse_continuous.iterate hMaps m).comp hLin.continuousOn
    (fun s hs => abs_le.mp (hBr s hs).1)
  exact g.continuousOn.comp hc (fun s hs => by
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using
      (g.inverse_iter_bound (hBr s hs).1 m).2)

/-- Compare at every forward step through a finite inverse itinerary. -/
theorem LanfordCertifiedPhaseGraph.compact_inverse_prefix {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (m : ℕ) {Fs : ℕ → ℝ → ℝ → ℝ}
    (hF : OldParamMovingLimit lanfordTrialBracket Fs
      (fun s => lanfordRealCoeffMap (g.Γ ((g.b^[m]) (g.seedCoord s))))) :
    ∀ k ≤ m, OldParamMovingLimit lanfordTrialBracket
      (fun n s => (normalizedRealReturn^[k]) (Fs n s))
      (fun s => lanfordRealCoeffMap (g.Γ ((g.b^[m-k]) (g.seedCoord s)))) := by
  have hBr := (lanford_phase_certified_depth32_bracket hp hNewton g)
  have hIn (s : ℝ) (hs : s ∈ lanfordTrialBracket) (k : ℕ) :
      |(g.b^[k]) (g.seedCoord s)| ≤ lanfordPhaseRadius := (g.inverse_iter_bound (hBr.1 s hs).1 k).2
  have hStep (k : ℕ) (s : ℝ) (hs : s ∈ lanfordTrialBracket) :
      EqOn (normalizedRealReturn (lanfordRealCoeffMap (g.Γ ((g.b^[k+1]) (g.seedCoord s)))))
        (lanfordRealCoeffMap (g.Γ ((g.b^[k]) (g.seedCoord s)))) (Icc (-1:ℝ) 1) := by
    have hInv : lanfordWeightedReturn (g.Γ ((g.b^[k+1]) (g.seedCoord s)))=
        g.Γ ((g.b^[k]) (g.seedCoord s)) := by
      rw [Function.iterate_succ_apply']
      exact g.inverse_return _ (hIn s hs k)
    intro y hy
    have hR := lanfordWeightedReturn_real_intertwines_forward
      (lanfordUnweight_domain_of_weighted_dist (g.domain _ (hIn s hs (k+1)))).forwardDomain (abs_le.mpr hy)
    rw [hInv] at hR
    exact hR.symm
  intro k hk
  induction k with
  | zero => simpa only [iterate_zero_apply,Nat.sub_zero] using hF
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_le hk
    let j := m-(k+1)
    have hInd := ih hk'.le
    have hj : m-k=j+1 := by dsimp only [j]; omega
    rw [hj] at hInd
    have hW (s : ℝ) (hs : s ∈ lanfordTrialBracket) :=
      lanford_strict_real_window_of_ball (g.domain _ (hIn s hs (j+1)))
    have hNew := (hInd.normalizedRealReturn hW).congr_right (hStep j)
    simpa only [iterate_succ_apply'] using hNew

/-- A single finite inverse suffix and the verified forward steps
preserve the moving-parameter limit. -/
theorem LanfordCertifiedPhaseGraph.compact_depth32_suffix {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (m : ℕ) {Fs : ℕ → ℝ → ℝ → ℝ}
    (hF : OldParamMovingLimit lanfordTrialBracket Fs
      (fun s => lanfordRealCoeffMap (g.Γ ((g.b^[m]) (g.seedCoord s))))) :
    ∀ k ≤ 32, OldParamMovingLimit lanfordTrialBracket
      (fun n s => (normalizedRealReturn^[k+m]) (Fs n s)) (fun s => lanfordRealCoeffMap (g.orbit k s)) := by
  have hBack := g.compact_inverse_prefix hp hNewton m hF m le_rfl
  obtain ⟨_,_,_,_,_,_,hBracket⟩ := lanford_phase_certified_depth32_bracket hp hNewton g
  intro k hk
  simp only [Function.iterate_add_apply]
  induction k with
  | zero => simpa only [iterate_zero_apply, Nat.sub_self, LanfordCertifiedPhaseGraph.orbit, LanfordCertifiedPhaseGraph.seed] using hBack
  | succ k ih =>
    have hk' := Nat.lt_of_succ_le hk
    have hh := ((ih hk'.le).normalizedRealReturn (fun s hs => (hBracket s hs k hk').1)).congr_right
      (fun s hs => (hBracket s hs k hk').2)
    simpa only [Function.iterate_succ_apply'] using hh

#print axioms LanfordCertifiedPhaseGraph.trialAmplitude_spec
#print axioms LanfordCertifiedPhaseGraph.trial_amplitude_separated
#print axioms LanfordCertifiedPhaseGraph.inverse_iter_bound
#print axioms LanfordCertifiedPhaseGraph.small_trial_predecessors
#print axioms LanfordCertifiedPhaseGraph.trial_predecessor_continuous
#print axioms LanfordCertifiedPhaseGraph.compact_inverse_prefix
#print axioms LanfordCertifiedPhaseGraph.compact_depth32_suffix

end
end FeigenbaumTangency
