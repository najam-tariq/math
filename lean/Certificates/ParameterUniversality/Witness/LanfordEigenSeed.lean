import Witness.LanfordEigenReplayAlgebra
import Witness.LanfordEigenReplayChecks

namespace FeigenbaumTangency
open Set
open scoped NNReal
noncomputable section

private theorem norm_sub_originUnit {v : WienerCoeffs} (h : v 0=1) :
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

private theorem lanford_stable_kernel_norm {ell : WienerCoeffs →L[ℝ] ℝ}
    (h0 : ell wienerOriginUnit=1) (hL : ‖ell‖ ≤ 1)
    {w : WienerCoeffs} (hw : ell w=0) :
    ‖w‖ ≤ 2*‖wienerTail w‖ := by
  have hh : w 0 • wienerOriginUnit+wienerZeroPrepend (wienerTail w)=w := by
    rw [wienerOriginUnit,wienerMonomial_smul,mul_one,wiener_head_add_tail]
  have hu := congrArg ell hh
  rw [map_add,map_smul,smul_eq_mul,h0,mul_one,hw] at hu
  have hHead : |w 0|≤‖wienerTail w‖ := by
    calc
      |w 0| = ‖ell (wienerZeroPrepend (wienerTail w))‖ := by
        rw [Real.norm_eq_abs,eq_neg_of_add_eq_zero_left hu,abs_neg]
      _ ≤ ‖ell‖*‖wienerZeroPrepend (wienerTail w)‖ := ell.le_opNorm _
      _ ≤ ‖wienerTail w‖ := by
        rw [wienerZeroPrepend_norm]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (wienerTail w))
  have ht : (∑' n, |w (n+1)|)=‖wienerTail w‖ := (wiener_norm_eq (wienerTail w)).symm
  rw [wiener_norm_tail_eq w,ht]
  linarith only [hHead]

/-- A small residual for a unit-head trial direction controls the exact
expanding component, without evaluating the left eigenfunctional. -/
theorem lanford_eigen_residual_to_expanding_component
    {A : WienerCoeffs→L[ℝ] WienerCoeffs} {ell : WienerCoeffs→L[ℝ] ℝ}
    {e v : WienerCoeffs} {lam mu δ : ℝ}
    (h0 : ell wienerOriginUnit=1) (he : ell e=1) (hL : ‖ell‖ ≤ 1) (hE : ‖e‖≤(3:ℝ)/2)
    (hAe : A e=lam • e) (hEll : ∀ y, ell (A y)=lam*ell y)
    (hStable : ∀ y, ell y=0 → ‖wienerTail (A y)‖≤((49:ℝ)/50)*‖wienerTail y‖)
    (hV : ‖v-wienerOriginUnit‖≤(1:ℝ)/3) (hmu : (7:ℝ)/2 ≤ mu)
    (hR : ‖A v-mu • v‖ ≤ δ) :
    (2:ℝ)/3 ≤ ell v ∧ ell v≤(4:ℝ)/3 ∧ |lam-mu|≤((3:ℝ)/2)*δ ∧ ‖v-ell v • e‖ ≤ 2*δ := by
  have hEval (y : WienerCoeffs) : |ell y|≤‖y‖ := by
    rw [←Real.norm_eq_abs]
    exact (ell.le_opNorm y).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg y))
  have hV' := (hEval (v-wienerOriginUnit)).trans hV
  rw [map_sub,h0] at hV'
  have hLow : (2:ℝ)/3 ≤ ell v := by linarith only [(abs_le.mp hV').1]
  have hUp : ell v≤(4:ℝ)/3 := by linarith only [(abs_le.mp hV').2]
  have hPos : 0 ≤ ell v := by linarith only [hLow]
  have hEig : |(lam-mu)*ell v| ≤ δ := by
    have h := (hEval (A v-mu • v)).trans hR
    rw [map_sub,map_smul,hEll,smul_eq_mul,←sub_mul] at h
    exact h
  have hEig' : |lam-mu|≤((3:ℝ)/2)*δ := by
    rw [abs_mul,abs_of_nonneg hPos] at hEig
    have h := mul_le_mul_of_nonneg_left hLow (abs_nonneg (lam-mu))
    linarith only [h,hEig]
  let w := v-ell v • e
  have hw : ell w=0 := by simp only [w,map_sub,map_smul,smul_eq_mul,he,mul_one,sub_self]
  have hForm : A w-mu • w=(A v-mu • v)-((lam-mu)*ell v) • e := by
    simp only [w,map_sub,map_smul,hAe,smul_sub,smul_smul,sub_mul,sub_smul,mul_comm lam,mul_comm mu]
    abel
  have hRw : ‖A w-mu • w‖≤((5:ℝ)/2)*δ := by
    rw [hForm]
    have ht := norm_sub_le (A v-mu • v) (((lam-mu)*ell v) • e)
    rw [norm_smul,Real.norm_eq_abs] at ht
    have hp := mul_le_mul hEig hE (norm_nonneg e) ((abs_nonneg _).trans hEig)
    linarith only [ht,hp,hR]
  have hT : ‖wienerTail w‖ ≤ δ := by
    have h := norm_sub_le (wienerTailCLM (A w)) (wienerTailCLM (A w-mu • w))
    rw [←map_sub,sub_sub_cancel,map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [hmu]),wienerTailCLM_apply,wienerTailCLM_apply] at h
    simp only [wienerTailCLM_apply] at h
    have hs := hStable w hw
    have hb := (wienerTail_norm_le (A w-mu • w)).trans hRw
    have hc := mul_le_mul_of_nonneg_right hmu (norm_nonneg (wienerTail w))
    linarith only [h,hs,hb,hc,norm_nonneg (wienerTail w)]
  exact ⟨hLow,hUp,hEig',(lanford_stable_kernel_norm h0 hL hw).trans
    (mul_le_mul_of_nonneg_left hT (by norm_num))⟩

namespace LanfordGrid

theorem trialVector_head : trialVector 0=1 := by
  have hh : (eigenRow.getD 0 0:ℝ)*10=(unit:ℝ) := by exact_mod_cast eigenHead_arithmetic
  rw [trialVector,lanfordWeight_zero,coeffs_apply]
  rw [←mul_div_assoc]
  exact (div_eq_iff unitR_pos.ne').2 (by linarith only [hh])

theorem trialVector_norm : ‖trialVector‖≤(115:ℝ)/100 := by
  let u := coeffs eigenRow unit
  have hu₀ : u 0=(1:ℝ)/10 := by
    have h : 10*u 0=1 := by simpa only [trialVector,u,lanfordWeight_zero] using trialVector_head
    linarith only [h]
  have ht : ‖trialVector‖=‖u‖+9*u 0 := by
    change ‖lanfordWeight u‖=_
    rw [wiener_norm_tail_eq (lanfordWeight u),wiener_norm_tail_eq u,lanfordWeight_zero]
    simp_rw [lanfordWeight_tail,hu₀]
    norm_num; ring
  have hh : 100*((mass eigenRow:ℝ)+9*(eigenRow.getD 0 0:ℝ)) ≤ 115*(unit:ℝ) := by
    exact_mod_cast eigenMass_arithmetic
  rw [ht,show ‖u‖=(mass eigenRow:ℝ)/(unit:ℝ) from norm_coeffs _ unit_pos]
  change (mass eigenRow:ℝ)/(unit:ℝ)+9*coeffs eigenRow unit 0 ≤ _
  rw [coeffs_apply,←mul_div_assoc,←add_div]
  apply (div_le_iff₀ unitR_pos).2
  linarith only [hh]

theorem trialLambda_bounds : (4669201609102:ℝ)/10^12 ≤ trialLambda ∧
    trialLambda≤(4669201609104:ℝ)/10^12 := by
  have h₁ : (4669201609102:ℝ)*(unit:ℝ) ≤ 10^12*(eigenScale:ℝ) := by
    exact_mod_cast eigenLambda_arithmetic.1
  have h₂ : (10:ℝ)^12*(eigenScale:ℝ) ≤ 4669201609104*(unit:ℝ) := by
    exact_mod_cast eigenLambda_arithmetic.2
  unfold trialLambda
  constructor
  · apply (le_div_iff₀ unitR_pos).2
    linarith only [h₁]
  · apply (div_le_iff₀ unitR_pos).2
    linarith only [h₂]

theorem lanfordWeight_smul (a : ℝ) (u : WienerCoeffs) :
    lanfordWeight (a • u)=a • lanfordWeight u := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
      simp only [lanfordWeight_zero,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
      ring
  | succ n => simp only [lanfordWeight_tail,lp.coeFn_smul,Pi.smul_apply]

theorem tight_center_eigen_residual :
    ‖lanfordReturnDerivative tightWeightedCenter trialVector-trialLambda • trialVector‖≤(3:ℝ)/10^24 := by
  have hDom := lanfordUnweight_domain_of_weighted_dist tightCenter_mem
  have harith : (eigenResidualUpper:ℝ)*10^25 ≤ 3*(unit:ℝ) := by exact_mod_cast eigenResidual_arithmetic
  have h := unweighted_eigen_residual_le.trans ((div_le_iff₀ unitR_pos).2
    (by linarith only [harith]) : (eigenResidualUpper:ℝ)/(unit:ℝ)≤(3:ℝ)/10^25)
  unfold lanfordReturnDerivative
  rw [undoNewtonTangent_eq_returnColumn hDom,trialVector,tightWeightedCenter,
    lanford_unweight_weight,lanford_unweight_weight,←lanfordWeight_smul,←lanfordWeight_sub_for_modulus]
  exact ((lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))).trans_eq (by norm_num)

theorem exact_fixed_point_eigen_residual {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hFix : lanfordWeightedNewton p=p) :
    ‖lanfordReturnDerivative p trialVector-trialLambda • trialVector‖≤(2:ℝ)/10^19 := by
  have hD := (lanfordReturnDerivative_variation_le hp tightCenter_mem).trans
    (mul_le_mul_of_nonneg_left (lanford_fixed_point_tight_enclosure hp hFix) (by norm_num : (0:ℝ) ≤ 150000))
  have ht := ((lanfordReturnDerivative p-lanfordReturnDerivative tightWeightedCenter).le_opNorm
    trialVector).trans (mul_le_mul hD trialVector_norm (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.sub_apply] at ht
  have hh := norm_sub_le_norm_sub_add_norm_sub (lanfordReturnDerivative p trialVector)
    (lanfordReturnDerivative tightWeightedCenter trialVector) (trialLambda • trialVector)
  linarith only [hh,ht,tight_center_eigen_residual]

end LanfordGrid

/-- The certified fixed-point ball has a usable forward derivative
bound, from the checked head and tail bounds for each column. -/
theorem lanfordReturn_derivative_norm_le_six {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    ‖lanfordReturnDerivative p‖ ≤ 6 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  apply norm_le_of_wiener_columns
  intro j
  let A := lanfordReturnDerivative p (wienerMonomial j 1)
  have h := lanfordReturn_column_bounds hp j
  change (if j=0 then (4:ℝ) ≤ A 0 else |A 0|≤(11:ℝ)/10) ∧
    ‖wienerTail A‖≤(7:ℝ)/10 at h
  change ‖A‖ ≤ 6
  have ht : (∑' n, |A (n+1)|)=‖wienerTail A‖ := (wiener_norm_eq (wienerTail A)).symm
  rw [wiener_norm_tail_eq A,ht]
  by_cases hj : j=0
  · subst j
    let o := wienerMonomial 0 1
    let N := lanfordWeightedNewtonTangent lanfordWeightedCenter o
    let C := lanfordReturnDerivative lanfordWeightedCenter o
    have hN := LanfordPolyBox.finite_center_column_headTail 0 (by decide)
    change |N 0|≤(5:ℝ)/1000 ∧ _ at hN
    have hcB : lanfordWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Metric.mem_closedBall_self (by norm_num)
    have hDom := lanfordUnweight_domain_of_weighted_dist hcB
    have hC : C 0=((4669:ℝ)/1000)-((3669:ℝ)/1000)*N 0 := by
      change undoNewtonTangent (fderiv ℝ lanfordWeightedNewton lanfordWeightedCenter) o 0=_
      rw [undoNewtonTangent_apply_zero,←lanfordWeightedNewton_tangent_eq_fderiv hDom]
      change ((4669:ℝ)/1000)*(wienerMonomial 0 1) 0-((3669:ℝ)/1000)*N 0=_
      simp only [wienerMonomial_apply,if_true,mul_one]
    have hv := lanfordReturn_derivative_block_variation hp (v:=o)
      (by simp [o,wienerMonomial_norm])
    have hv₀ : |A 0-C 0| ≤ (53:ℝ)/100 := hv.1
    have hA0 : 0 ≤ A 0 := by
      have hh : (4:ℝ) ≤ A 0 := h.1
      linarith only [hh]
    rw [abs_of_nonneg hA0]
    linarith only [h.2,hC,(abs_le.mp hN.1).1,(abs_le.mp hv₀).2]
  · rw [if_neg hj] at h
    linarith only [h.1,h.2]

/-- The high precision chart can be seeded directly on the rounded
rational eigenline, without computing the left eigenfunctional. -/
theorem exists_lanford_rational_forward_seed :
    ∃ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      lanfordWeightedReturn p=p ∧
      ∃ (lam : ℝ) (Φ : ℝ→WienerCoeffs),
        (4669201609101:ℝ)/10^12 ≤ lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
        Φ 0=p ∧
        LipschitzOnWith 5 Φ (Metric.closedBall 0 ((1:ℝ)/400000000)) ∧
        ∀ t : ℝ, |t|≤(1:ℝ)/400000000 →
          Φ t∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) ∧
          ‖Φ t-(LanfordGrid.tightWeightedCenter+t • LanfordGrid.trialVector)‖≤
            (11:ℝ)/10^25+(4:ℝ)/10^19*|t|+800000000*t^2 := by
  obtain ⟨p,hpB,hFix,hReturn,ell,e,lam,Γ,hLam,he,hAe,h0,hL,hE,hEll,hStable,hΓ0,hΓL,hΓ⟩ :=
    exists_lanford_expanding_seed_enclosure
  let v := LanfordGrid.trialVector
  have hNorm : ‖v-wienerOriginUnit‖≤(1:ℝ)/3 := by
    rw [norm_sub_originUnit LanfordGrid.trialVector_head]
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
  have heq : (p+(t*ell v) • e)-(LanfordGrid.tightWeightedCenter+t • v)=
      (p-LanfordGrid.tightWeightedCenter)-t • (v-ell v • e) := by
    rw [smul_sub,smul_smul]
    abel
  have hLin := norm_sub_le (p-LanfordGrid.tightWeightedCenter) (t • (v-ell v • e))
  rw [norm_smul,Real.norm_eq_abs] at hLin
  have hSum := norm_sub_le_norm_sub_add_norm_sub (Γ (t*ell v)) (p+(t*ell v) • e)
    (LanfordGrid.tightWeightedCenter+t • v)
  rw [heq] at hSum
  have hS : |t*ell v|≤((4:ℝ)/3)*|t| := by
    rw [abs_mul,abs_of_nonneg hPos,mul_comm |t|]
    exact mul_le_mul_of_nonneg_right hUp (abs_nonneg _)
  have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hS 2)
    (by norm_num : (0:ℝ) ≤ 446250000)
  have hExp := mul_le_mul_of_nonneg_left hVec (abs_nonneg t)
  have hP := LanfordGrid.lanford_fixed_point_tight_enclosure hpB hFix
  simp only [sq_abs,mul_pow] at hQuad
  simp only [mul_pow,sq_abs] at hSq
  have hQuad' := hQuad.trans (hSq.trans (show
    446250000*((4/3:ℝ)^2*t^2) ≤ 800000000*t^2 by nlinarith only [sq_nonneg t]))
  change ‖Γ (t*ell v)-(LanfordGrid.tightWeightedCenter+t • v)‖ ≤ _
  linarith only [hSum,hLin,hQuad',hExp,hP]

def lanfordForwardTrialLow : ℝ := (346926085:ℝ)/10^24

def lanfordForwardTrialHigh : ℝ := (372945541:ℝ)/10^24

/-- Concrete 24-step trial bracket, with one continuous seed path for
every parameter in the bracket. This is only the initial enclosure. -/
theorem exists_lanford_forward_trial_bracket :
    let I := Icc lanfordForwardTrialLow lanfordForwardTrialHigh
    ∃ Ψ : ℝ→WienerCoeffs, ContinuousOn Ψ I ∧ ∀ s∈I,
      Ψ s∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) ∧
      ‖Ψ s-(LanfordGrid.tightWeightedCenter-s • LanfordGrid.trialVector)‖≤(113:ℝ)/10^24 := by
  obtain ⟨p,hp,hN,hR,lam,Φ,hl,hu,h0,hLip,hΦ⟩ := exists_lanford_rational_forward_seed
  let I := Icc lanfordForwardTrialLow lanfordForwardTrialHigh
  have hAB (s : ℝ) (hs : s∈I) : 0 ≤ s ∧ s ≤ lanfordForwardTrialHigh := by
    exact ⟨(by norm_num [lanfordForwardTrialLow] : 0 ≤ lanfordForwardTrialLow).trans hs.1,hs.2⟩
  have hAbs (s : ℝ) (hs : s∈I) : |-s|≤(1:ℝ)/400000000 := by
    rw [abs_neg,abs_of_nonneg (hAB s hs).1]
    exact (hAB s hs).2.trans (by norm_num [lanfordForwardTrialHigh])
  have hMap : MapsTo (fun s : ℝ => -s) I (Metric.closedBall 0 ((1:ℝ)/400000000)) := by
    intro s hs
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hAbs s hs
  refine ⟨fun s => Φ (-s),hLip.continuousOn.comp (continuous_neg.continuousOn) hMap,?_⟩
  intro s hs
  obtain ⟨hD,hE⟩ := hΦ (-s) (hAbs s hs)
  rw [neg_smul,←sub_eq_add_neg] at hE
  refine ⟨hD,hE.trans ?_⟩
  simp only [abs_neg,abs_of_nonneg (hAB s hs).1,neg_sq]
  have hSq := pow_le_pow_left₀ (hAB s hs).1 (hAB s hs).2 2
  have hLin := (hAB s hs).2
  norm_num [lanfordForwardTrialHigh] at hSq hLin
  linarith only [hSq,hLin]

#print axioms lanford_eigen_residual_to_expanding_component
#print axioms LanfordGrid.tight_center_eigen_residual
#print axioms LanfordGrid.exact_fixed_point_eigen_residual
#print axioms lanfordReturn_derivative_norm_le_six
#print axioms exists_lanford_rational_forward_seed
#print axioms exists_lanford_forward_trial_bracket

end
end FeigenbaumTangency
