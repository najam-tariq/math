import Witness.LanfordDeepCenter

namespace FeigenbaumTangency
open Set
open scoped NNReal
noncomputable section
open LanfordGrid

private theorem deep_norm_sub_originUnit {v : WienerCoeffs} (h : v 0=1) :
    ‖v-wienerOriginUnit‖=‖v‖-1 := by
  have h₀ : (v-wienerOriginUnit) 0=0 := by
    simp only [lp.coeFn_sub,Pi.sub_apply,wienerOriginUnit,wienerMonomial_apply,if_true,h,sub_self]
  have hT : (∑' n, |(v-wienerOriginUnit) (n+1)|)=(∑' n, |v (n+1)|) := by
    apply tsum_congr
    intro n
    simp only [lp.coeFn_sub,Pi.sub_apply,wienerOriginUnit,wienerMonomial_apply,if_neg (Nat.succ_ne_zero n),
      sub_zero]
  rw [wiener_norm_tail_eq (v-wienerOriginUnit),wiener_norm_tail_eq v,h₀,h,abs_zero,abs_one,hT,zero_add]
  ring

/-- The high precision chart can be seeded directly on the rounded
rational eigenline, without computing the left eigenfunctional. -/
theorem exists_lanford_seed_relative_to_fixed :
    ∃ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      lanfordWeightedReturn p=p ∧
      ∃ (lam : ℝ) (Φ : ℝ→WienerCoeffs),
        (4669201609101:ℝ)/10^12 ≤ lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
        Φ 0=p ∧
        LipschitzOnWith 5 Φ (Metric.closedBall 0 ((1:ℝ)/400000000)) ∧
        ∀ t : ℝ, |t|≤(1:ℝ)/400000000 →
          Φ t∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) ∧
          ‖Φ t-(p+t • LanfordGrid.trialVector)‖≤
            (4:ℝ)/10^19*|t|+800000000*t^2 := by
  obtain ⟨p,hpB,hFix,hReturn,ell,e,lam,Γ,hLam,he,hAe,h0,hL,hE,hEll,hStable,hΓ0,hΓL,hΓ⟩ :=
    exists_lanford_expanding_seed_enclosure
  let v := LanfordGrid.trialVector
  have hNorm : ‖v-wienerOriginUnit‖≤(1:ℝ)/3 := by
    rw [deep_norm_sub_originUnit LanfordGrid.trialVector_head]
    linarith only [LanfordGrid.trialVector_norm]
  have hμ := LanfordGrid.trialLambda_bounds
  obtain ⟨hLow,hUp,hLamErr,hVec⟩ := lanford_eigen_residual_to_expanding_component h0 he hL hE hAe
    hEll hStable hNorm (by linarith only [hμ.1])
    (LanfordGrid.exact_fixed_point_eigen_residual hpB hFix)
  have hPos : 0 ≤ ell v := by linarith only [hLow]
  have hX (t : ℝ) (ht : |t|≤(1:ℝ)/400000000) :
      |t*ell v|≤(1:ℝ)/255001700 := by
    rw [abs_mul,abs_of_nonneg hPos]
    exact (mul_le_mul ht hUp hPos (by norm_num)).trans (by norm_num)
  let Φ := fun t : ℝ => Γ (t*ell v)
  have hLΦ : LipschitzOnWith 5 Φ (Metric.closedBall 0 ((1:ℝ)/400000000)) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    have hxp : x*ell v∈Metric.closedBall 0 ((1:ℝ)/255001700) := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using
        hX x (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hx)
    have hyp : y*ell v∈Metric.closedBall 0 ((1:ℝ)/255001700) := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using
        hX y (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hy)
    have hh := (lipschitzOnWith_iff_norm_sub_le.mp hΓL) hxp hyp
    have hxy : ‖x*ell v-y*ell v‖≤((4:ℝ)/3)*‖x-y‖ := by
      rw [←sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hPos]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hUp (abs_nonneg _)
    change ‖Γ (x*ell v)-Γ (y*ell v)‖≤(5:ℝ)*‖x-y‖
    refine (hh.trans (mul_le_mul_of_nonneg_left hxy (by positivity))).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [NNReal.coe_div]) (norm_nonneg _)
  refine ⟨p,hpB,hFix,hReturn,lam,Φ,?_,?_,by simp only [Φ,zero_mul,hΓ0],hLΦ,fun t ht => ?_⟩
  · linarith only [hμ.1,(abs_le.mp hLamErr).1]
  · linarith only [hμ.2,(abs_le.mp hLamErr).2]
  obtain ⟨hG,_,hQuad,_⟩ := hΓ (t*ell v) (hX t ht)
  refine ⟨hG,?_⟩
  have heq : (p+(t*ell v) • e)-(p+t • v)=
      (p-p)-t • (v-ell v • e) := by
    rw [smul_sub,smul_smul]
    abel
  have hLin := norm_sub_le (p-p) (t • (v-ell v • e))
  rw [norm_smul,Real.norm_eq_abs] at hLin
  have hSum := norm_sub_le_norm_sub_add_norm_sub (Γ (t*ell v)) (p+(t*ell v) • e)
    (p+t • v)
  rw [heq] at hSum
  have hS : |t*ell v|≤((4:ℝ)/3)*|t| := by
    rw [abs_mul,abs_of_nonneg hPos,mul_comm |t|]
    exact mul_le_mul_of_nonneg_right hUp (abs_nonneg _)
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hS 2)
    (by norm_num : (0:ℝ) ≤ 446250000)
  have hExp := mul_le_mul_of_nonneg_left hVec (abs_nonneg t)
  simp only [sq_abs,mul_pow] at hQuad
  simp only [mul_pow,sq_abs] at hSq
  have hQuad' := hQuad.trans (hSq.trans (show
    446250000*((4/3:ℝ)^2*t^2) ≤ 800000000*t^2 by nlinarith only [sq_nonneg t]))
  change ‖Γ (t*ell v)-(p+t • v)‖ ≤ _
  rw [sub_self] at hLin hSum
  simp only [norm_zero,zero_add] at hLin
  linarith only [hSum,hLin,hQuad',hExp]

def lanfordDepth32Low : ℝ := (4140379841:ℝ)/10^10

def lanfordDepth32High : ℝ := (4140380141:ℝ)/10^10

def lanfordDepth32Input (s : ℝ) : ℝ := -(10*s/trialLambda^32)

def lanfordDeepLine (t : ℝ) : WienerCoeffs := deepWeightedCenter+t • trialVector

theorem lanfordDepth32_input_bound (s : ℝ) (hs : s∈Icc lanfordDepth32Low lanfordDepth32High) :
    |lanfordDepth32Input s|≤(16:ℝ)/10^22 := by
  have hL : 0 < trialLambda := by linarith only [trialLambda_bounds.1]
  have h0 : 0 ≤ s := (by norm_num [lanfordDepth32Low] : 0 ≤ lanfordDepth32Low).trans hs.1
  unfold lanfordDepth32Input
  rw [abs_neg,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (pow_pos hL _)).2
  have hμ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4669201609102/10^12)
    trialLambda_bounds.1 32
  calc
    10*s ≤ 10*lanfordDepth32High := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
    _ ≤ ((16:ℝ)/10^22)*(((4669201609102:ℝ)/10^12)^32) := by
      norm_num [lanfordDepth32High]
    _ ≤ _ := mul_le_mul_of_nonneg_left hμ (by norm_num)

/-- One exact continuous seed path for the narrower depth-32 trial bracket. -/
theorem exists_lanford_depth32_seed :
    let I := Icc lanfordDepth32Low lanfordDepth32High
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧ ∀ s∈I,
      Ψ s∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) ∧
      ‖Ψ s-lanfordDeepLine (lanfordDepth32Input s)‖≤(206:ℝ)/10^35 := by
  obtain ⟨p,hp,hFix,_,_,Φ,_,_,_,hL,hΦ⟩ := exists_lanford_seed_relative_to_fixed
  let I := Icc lanfordDepth32Low lanfordDepth32High
  have hm : MapsTo lanfordDepth32Input I (Metric.closedBall 0 ((1:ℝ)/400000000)) := by
    intro s hs
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using
      (lanfordDepth32_input_bound s hs).trans (by norm_num : (16:ℝ)/10^22 ≤ 1/400000000)
  have hc : Continuous lanfordDepth32Input := by
    unfold lanfordDepth32Input
    exact ((continuous_const.mul continuous_id).div_const _).neg
  refine ⟨fun s => Φ (lanfordDepth32Input s),hL.continuousOn.comp hc.continuousOn hm,?_⟩
  intro s hs
  let t := lanfordDepth32Input s
  have ht : |t|≤(16:ℝ)/10^22 := lanfordDepth32_input_bound s hs
  obtain ⟨hB,hE⟩ := hΦ t (ht.trans (by norm_num))
  refine ⟨hB,?_⟩
  have hh := norm_sub_le_norm_sub_add_norm_sub (Φ t) (p+t • trialVector) (deepWeightedCenter+t • trialVector)
  rw [add_sub_add_right_eq_sub] at hh
  have hP := deepCenter_fixed_point_enclosure hp hFix
  have hT := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4/10^19)
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (by norm_num : (0:ℝ) ≤ 800000000)
  rw [sq_abs] at hSq
  change ‖Φ t-(deepWeightedCenter+t • trialVector)‖ ≤ _
  linarith only [hh,hE,hP,hT,hSq]

#print axioms exists_lanford_seed_relative_to_fixed
#print axioms exists_lanford_depth32_seed

end
end FeigenbaumTangency
