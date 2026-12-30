import Witness.LanfordCertifiedFixedPoint
import Witness.LanfordWeightedReturnBlocks
import Witness.LanfordHeadTailSplit
import Witness.LanfordSplitCenterColumns

namespace FeigenbaumTangency
open Set LanfordPolyBox
noncomputable section

private theorem center_newton_cols_head_tail (j : ℕ) :
    let v := lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1)
    |v 0| ≤ (if j=0 then (5:ℝ)/1000 else 147/1000) ∧
    ‖wienerTail v‖ ≤ (646:ℝ)/1000 := by
  by_cases hj : j<13
  · exact finite_center_column_headTail j hj
  · have hp : lanfordWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
      Metric.mem_closedBall_self (by norm_num)
    have h := lanfordWeightedNewton_tail_geometric hp lanford_center_Z₂_norm (by omega : 0<j)
    have e₁ : ((1:ℝ)/2)^j≤((1:ℝ)/2)^13 := pow_right_anti₀ (by norm_num) (by norm_num) (by omega)
    have e₂ : ((7:ℝ)/10)^j≤((7:ℝ)/10)^13 := pow_right_anti₀ (by norm_num) (by norm_num) (by omega)
    norm_num at e₁ e₂
    let v := lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1)
    have hv : ‖v‖≤(12:ℝ)/100 := by linarith only [h,e₁,e₂]
    have h0 : j≠0 := by omega
    dsimp only
    rw [if_neg h0]
    exact ⟨(wiener_abs_coeff_le v 0).trans (hv.trans (by norm_num)),
      (wienerTail_norm_le v).trans (hv.trans (by norm_num))⟩

theorem lanfordReturn_center_column_bounds (j : ℕ) :
    let v := lanfordReturnDerivative lanfordWeightedCenter (wienerMonomial j 1)
    (if j=0 then (465:ℝ)/100≤v 0 else |v 0|≤(54:ℝ)/100) ∧
    ‖wienerTail v‖≤(646:ℝ)/1000 := by
  let N := lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1)
  have h := center_newton_cols_head_tail j
  dsimp only at h
  let A := lanfordReturnDerivative lanfordWeightedCenter (wienerMonomial j 1)
  have hp : lanfordWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall_self (by norm_num)
  have D := lanfordUnweight_domain_of_weighted_dist hp
  have h0 : A 0=((4669:ℝ)/1000)*wienerMonomial j 1 0-((3669:ℝ)/1000)*N 0 := by
    change undoNewtonTangent (fderiv ℝ lanfordWeightedNewton lanfordWeightedCenter)
      (wienerMonomial j 1) 0=_
    rw [undoNewtonTangent_apply_zero,←lanfordWeightedNewton_tangent_eq_fderiv D]
  have ht : wienerTail A=wienerTail N := by
    apply lp.ext
    funext n
    change undoNewtonTangent (fderiv ℝ lanfordWeightedNewton lanfordWeightedCenter)
      (wienerMonomial j 1) (n+1)=N (n+1)
    rw [undoNewtonTangent_apply_succ,←lanfordWeightedNewton_tangent_eq_fderiv D]
  refine ⟨?_,ht.symm ▸ h.2⟩
  dsimp only
  by_cases hj : j=0
  · rw [if_pos hj,h0,wienerMonomial_apply,if_pos (by simpa using hj.symm)]
    have hh := h.1
    rw [if_pos hj] at hh
    linarith only [(abs_le.mp hh).2]
  · rw [if_neg hj,h0,wienerMonomial_apply,if_neg (by simpa using Ne.symm hj)]
    have hh := h.1
    rw [if_neg hj] at hh
    rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3669/1000)]
    linarith only [hh]

theorem lanfordReturn_derivative_block_variation {p v : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) (hv : ‖v‖≤1) :
    let A := lanfordReturnDerivative p v
    let B := lanfordReturnDerivative lanfordWeightedCenter v
    |A 0-B 0|≤(53:ℝ)/100 ∧ ‖wienerTail A-wienerTail B‖≤(53:ℝ)/1000 := by
  dsimp only
  let E := lanfordWienerReturnTangent (lanfordUnweight p) (lanfordUnweight v)
  let F := lanfordWienerReturnTangent (lanfordUnweight lanfordWeightedCenter) (lanfordUnweight v)
  have hq : ‖E-F‖≤(53:ℝ)/1000 := lanfordWeightedNewton_split_tangent_variation_le hp hv
  have h₀ : lanfordWeightedCenter∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall_self (by norm_num)
  simp_rw [lanfordReturnDerivative,undoNewtonTangent_eq_returnColumn
    (lanfordUnweight_domain_of_weighted_dist hp),
    undoNewtonTangent_eq_returnColumn (lanfordUnweight_domain_of_weighted_dist h₀)]
  constructor
  · rw [lanfordWeight_zero,lanfordWeight_zero]
    change |10*E 0-10*F 0|≤(53:ℝ)/100
    rw [show 10*E 0-10*F 0=10*(E-F) 0 by change _=10*(E 0-F 0); ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    linarith only [(wiener_abs_coeff_le (E-F) 0).trans hq]
  · have h (X : WienerCoeffs) : wienerTail (lanfordWeight X)=wienerTail X := by
      apply lp.ext
      funext n
      exact lanfordWeight_tail X n
    rw [h,h,←wienerTailCLM_apply E,←wienerTailCLM_apply F,←map_sub,wienerTailCLM_apply]
    exact (wienerTail_norm_le _).trans hq

/-- Columnwise numerical bounds for the actual unpreconditioned
renormalization derivative throughout the certified coefficient ball. -/
theorem lanfordReturn_column_bounds {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) (j : ℕ) :
    let A := lanfordReturnDerivative p (wienerMonomial j 1)
    (if j=0 then (4:ℝ)≤A 0 else |A 0|≤(11:ℝ)/10) ∧
    ‖wienerTail A‖≤(7:ℝ)/10 := by
  let v := wienerMonomial j 1
  let A := lanfordReturnDerivative p v
  let B := lanfordReturnDerivative lanfordWeightedCenter v
  have hv : ‖v‖≤1 := by simp [v,wienerMonomial_norm]
  have ht : |A 0-B 0|≤(53:ℝ)/100 ∧ ‖wienerTail A-wienerTail B‖≤(53:ℝ)/1000 :=
    lanfordReturn_derivative_block_variation hp hv
  have hb := lanfordReturn_center_column_bounds j
  dsimp only at hb
  have hN := norm_add_le (wienerTail A-wienerTail B) (wienerTail B)
  rw [sub_add_cancel] at hN
  refine ⟨?_,by linarith only [hN,ht.2,hb.2]⟩
  have hb0 : if j=0 then (465:ℝ)/100≤B 0 else |B 0|≤(54:ℝ)/100 := hb.1
  by_cases h0 : j=0
  · rw [if_pos h0] at hb0
    change if j=0 then (4:ℝ)≤A 0 else |A 0|≤(11:ℝ)/10
    rw [if_pos h0]
    linarith only [hb0,(abs_le.mp ht.1).1]
  · rw [if_neg h0] at hb0
    change if j=0 then (4:ℝ)≤A 0 else |A 0|≤(11:ℝ)/10
    rw [if_neg h0]
    have hh := abs_add_le (A 0-B 0) (B 0)
    rw [sub_add_cancel] at hh
    linarith only [hh,ht.1,hb0]

/-- The exact return derivative has an expanding complementary
line and a contracting invariant hyperplane in the tail norm. -/
theorem lanfordReturn_derivative_hyperbolic_quantitative {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    let A := lanfordReturnDerivative p
    ∃ (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs) (lam : ℝ),
      (7:ℝ)/2≤lam ∧ ell e=1 ∧ ell (wienerMonomial 0 1)=1 ∧ A e=lam • e ∧
      (∀ v, ell (A v)=lam*ell v) ∧
      (∀ v, ell v=0 → ‖wienerTail (A v)‖≤((49:ℝ)/50)*‖wienerTail v‖) ∧
      (∀ v, ell v=0 → ∀ n : ℕ, ‖(A^[n]) v‖≤((7:ℝ)/5)*(((49:ℝ)/50)^n)*‖v‖) ∧
      ‖ell‖≤1 ∧ ‖e‖≤(3:ℝ)/2 ∧ ‖wienerTail e‖≤(1:ℝ)/3 := by
  dsimp only
  let A := lanfordReturnDerivative p
  let e₀ := wienerMonomial 0 1
  let a := A e₀ 0
  let c := wienerTail (A e₀)
  let b := (wienerCoeffCLM 0).comp (A.comp wienerZeroPrependCLM)
  let D := wienerTailCLM.comp (A.comp wienerZeroPrependCLM)
  have h0 := lanfordReturn_column_bounds hp 0
  have ha : 4≤a := h0.1
  have hc : ‖c‖≤(7:ℝ)/10 := h0.2
  have hBD (j : ℕ) : ‖b (wienerMonomial j 1)‖≤(11:ℝ)/10 ∧
      ‖D (wienerMonomial j 1)‖≤(7:ℝ)/10 := by
    have h := lanfordReturn_column_bounds hp (j+1)
    dsimp only at h
    rw [if_neg (Nat.succ_ne_zero j)] at h
    have hB : b (wienerMonomial j 1)=A (wienerMonomial (j+1) 1) 0 := by
      change A (wienerZeroPrepend (wienerMonomial j 1)) 0=_
      rw [wienerZeroPrepend_monomial]
    have hD : D (wienerMonomial j 1)=wienerTail (A (wienerMonomial (j+1) 1)) := by
      change wienerTail (A (wienerZeroPrepend (wienerMonomial j 1)))=_
      rw [wienerZeroPrepend_monomial]
    rw [hB,hD,Real.norm_eq_abs]
    exact h
  have hb : ‖b‖≤(11:ℝ)/10 := b.opNorm_le_bound (by norm_num)
    (norm_le_of_wiener_columns b (fun j => (hBD j).1))
  have hD : ‖D‖≤(7:ℝ)/10 := D.opNorm_le_bound (by norm_num)
    (norm_le_of_wiener_columns D (fun j => (hBD j).2))
  obtain ⟨l,lam,u,hl,hlam,hLeft,hHead,hTail,hpos,hStable⟩ :=
    exists_headTail_hyperbolic_split ha hb hc hD
  let ell := wienerCoeffCLM 0+l.comp wienerTailCLM
  have hEll (v : WienerCoeffs) : ell v=v 0+l (wienerTail v) := rfl
  have hA (v : WienerCoeffs) :
      A v 0=a*v 0+b (wienerTail v) ∧
      wienerTail (A v)=v 0 • c+D (wienerTail v) := by
    have hs : v 0 • e₀+wienerZeroPrepend (wienerTail v)=v := by
      rw [show e₀=wienerMonomial 0 1 from rfl,wienerMonomial_smul,mul_one,wiener_head_add_tail]
    have hMap := congrArg A hs
    rw [map_add,map_smul] at hMap
    constructor
    · have h := congrArg (wienerCoeffCLM 0) hMap
      rw [map_add,map_smul,smul_eq_mul] at h
      change v 0*a+b (wienerTail v)=A v 0 at h
      rw [mul_comm (v 0) a] at h
      exact h.symm
    · have h := congrArg wienerTailCLM hMap
      rw [map_add,map_smul] at h
      exact h.symm
  let e := e₀+wienerZeroPrepend u
  have e0 : e 0=1 := by
    change (e₀+wienerZeroPrepend u) 0=1
    rw [lp.coeFn_add,Pi.add_apply,wienerZeroPrepend_zero,add_zero]
    change wienerMonomial 0 1 0=1
    rw [wienerMonomial_apply,if_pos rfl]
  have et : wienerTail e=u := by
    apply lp.ext
    funext n
    change (e₀+wienerZeroPrepend u) (n+1)=u n
    rw [lp.coeFn_add,Pi.add_apply,wienerZeroPrepend_succ]
    change wienerMonomial 0 1 (n+1)+u n=u n
    rw [wienerMonomial_apply,if_neg (Nat.succ_ne_zero n),zero_add]
  have hAe : A e=lam • e := by
    obtain ⟨hh,ht⟩ := hA e
    rw [e0,et,mul_one,hHead] at hh
    rw [e0,et,one_smul,hTail] at ht
    apply lp.ext
    funext n
    cases n with
    | zero =>
      change A e 0=lam*e 0
      rw [hh,e0,mul_one]
    | succ n =>
      change wienerTail (A e) n=lam*wienerTail e n
      rw [ht,et]
      rfl
  have hpE : 0<ell e := by rw [hEll,e0,et]; linarith only [hpos]
  let e' := (ell e)⁻¹ • e
  have hEe : ell e'=1 := by
    change ell ((ell e)⁻¹ • e)=1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hpE.ne']
  have hAe' : A e'=lam • e' := by
    change A ((ell e)⁻¹ • e)=lam • ((ell e)⁻¹ • e)
    rw [map_smul,hAe,smul_comm]
  have hIdentify (v : WienerCoeffs) : ell (A v)=lam*ell v := by
    rw [hEll,hEll,(hA v).1,(hA v).2]
    exact hLeft _ _
  have hContract (v : WienerCoeffs) (hv : ell v=0) :
      ‖wienerTail (A v)‖≤((49:ℝ)/50)*‖wienerTail v‖ := by
    rw [(hA v).2]
    exact hStable _ _ (by rwa [hEll] at hv)
  have hTail0 : wienerTail e₀=0 := by
    apply lp.ext
    funext n
    change wienerMonomial 0 1 (n+1)=0
    rw [wienerMonomial_apply,if_neg (Nat.succ_ne_zero n)]
  have hEll0 : ell e₀=1 := by
    rw [hEll,hTail0,map_zero,add_zero]
    change wienerMonomial 0 1 0=1
    rw [wienerMonomial_apply,if_pos rfl]
  have hEllNorm : ‖ell‖≤1 := ell.opNorm_le_bound (by norm_num) (fun w => by
    have hb' := (l.le_opNorm (wienerTail w)).trans
      (mul_le_mul_of_nonneg_right (hl.trans (by norm_num : (2:ℝ)/5≤1)) (norm_nonneg _))
    rw [one_mul] at hb'
    have hT : (∑' k : ℕ, |w (k+1)|)=‖wienerTail w‖ := (wiener_norm_eq (wienerTail w)).symm
    rw [hEll,one_mul,wiener_norm_tail_eq w,hT]
    exact (norm_add_le _ _).trans (add_le_add (le_of_eq (Real.norm_eq_abs _)) hb'))
  have hu : ‖u‖≤(1:ℝ)/4 := by
    have h := norm_add_le c (D u)
    have hD' := (D.le_opNorm u).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg u))
    rw [hTail,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [hlam])] at h
    have hLam := mul_le_mul_of_nonneg_right hlam (norm_nonneg u)
    linarith only [h,hc,hD',hLam]
  have hi : ‖(ell e)⁻¹‖≤(10:ℝ)/9 := by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpE)]
    have hpos' : (9:ℝ)/10≤ell e := by rwa [hEll,e0,et]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<9/10) hpos').trans (by norm_num)
  have hE : ‖e‖≤(5:ℝ)/4 := by
    have hT : (∑' k : ℕ, |e (k+1)|)=‖wienerTail e‖ := (wiener_norm_eq (wienerTail e)).symm
    rw [wiener_norm_tail_eq e,e0,abs_one,hT,et]
    linarith only [hu]
  have hE' : ‖e'‖≤(3:ℝ)/2 := by
    calc
      ‖e'‖ = ‖(ell e)⁻¹‖*‖e‖ := norm_smul _ _
      _ ≤ ((10:ℝ)/9)*((5:ℝ)/4) := mul_le_mul hi hE (norm_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have hT' : ‖wienerTail e'‖≤(1:ℝ)/3 := by
    change ‖wienerTail ((ell e)⁻¹ • e)‖≤_
    rw [←wienerTailCLM_apply,map_smul,wienerTailCLM_apply,et,norm_smul]
    exact (mul_le_mul hi hu (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨ell,e',lam,hlam,hEe,hEll0,hAe',hIdentify,hContract,?_,hEllNorm,hE',hT'⟩
  intro v hv n
  have hNorm (w : WienerCoeffs) (hw : ell w=0) : ‖w‖≤((7:ℝ)/5)*‖wienerTail w‖ := by
    have he : w 0=-(l (wienerTail w)) := by
      apply eq_neg_of_add_eq_zero_left
      rwa [hEll] at hw
    have hm := (l.le_opNorm (wienerTail w)).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    have hT : (∑' k : ℕ, |w (k+1)|)=‖wienerTail w‖ :=
      (wiener_norm_eq (wienerTail w)).symm
    rw [wiener_norm_tail_eq w,he,abs_neg,←Real.norm_eq_abs,hT]
    calc
      ‖l (wienerTail w)‖+‖wienerTail w‖ ≤ (2:ℝ)/5*‖wienerTail w‖+‖wienerTail w‖ :=
        by linarith only [hm]
      _ = ((7:ℝ)/5)*‖wienerTail w‖ := by ring
  have hI (k : ℕ) : ell ((A^[k]) v)=0 ∧
      ‖wienerTail ((A^[k]) v)‖≤(((49:ℝ)/50)^k)*‖wienerTail v‖ := by
    induction k with
    | zero => simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using
        And.intro hv (le_refl ‖wienerTail v‖)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨by rw [hIdentify,ih.1,mul_zero],?_⟩
      have h := hContract ((A^[k]) v) ih.1
      have hr := mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0:ℝ)≤49/50)
      exact (h.trans hr).trans_eq (by rw [pow_succ]; ring)
  calc
    ‖(A^[n]) v‖ ≤ ((7:ℝ)/5)*‖wienerTail ((A^[n]) v)‖ := hNorm _ (hI n).1
    _ ≤ ((7:ℝ)/5)*((((49:ℝ)/50)^n)*‖wienerTail v‖) :=
      mul_le_mul_of_nonneg_left (hI n).2 (by norm_num)
    _ ≤ ((7:ℝ)/5)*(((49:ℝ)/50)^n)*‖v‖ := by
      rw [mul_assoc]
      gcongr
      exact wienerTail_norm_le v

theorem lanfordReturn_derivative_hyperbolic {p : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    let A := lanfordReturnDerivative p
    ∃ (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs) (lam : ℝ),
      (7:ℝ)/2≤lam ∧ ell e=1 ∧ ell (wienerMonomial 0 1)=1 ∧ A e=lam • e ∧
      (∀ v, ell (A v)=lam*ell v) ∧
      (∀ v, ell v=0 → ‖wienerTail (A v)‖≤((49:ℝ)/50)*‖wienerTail v‖) ∧
      (∀ v, ell v=0 → ∀ n : ℕ, ‖(A^[n]) v‖≤((7:ℝ)/5)*(((49:ℝ)/50)^n)*‖v‖) := by
  obtain ⟨ell,e,lam,hLam,hEe,hEll0,hAe,hEll,hContract,hPow,_⟩ :=
    lanfordReturn_derivative_hyperbolic_quantitative hp
  exact ⟨ell,e,lam,hLam,hEe,hEll0,hAe,hEll,hContract,hPow⟩

theorem exists_lanford_hyperbolic_fixed_point :
    ∃ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedReturn p=p ∧
      ∃ (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs) (lam : ℝ),
        (7:ℝ)/2≤lam ∧ ell e=1 ∧ ell (wienerMonomial 0 1)=1 ∧ (fderiv ℝ lanfordWeightedReturn p) e=lam • e ∧
        (∀ v, ell ((fderiv ℝ lanfordWeightedReturn p) v)=lam*ell v) ∧
        (∀ v, ell v=0 → ‖wienerTail ((fderiv ℝ lanfordWeightedReturn p) v)‖≤
          ((49:ℝ)/50)*‖wienerTail v‖) ∧
        (∀ v, ell v=0 → ∀ n : ℕ,
          ‖((fderiv ℝ lanfordWeightedReturn p)^[n]) v‖≤((7:ℝ)/5)*(((49:ℝ)/50)^n)*‖v‖) := by
  obtain ⟨p,hp,_⟩ := existsUnique_lanford_weighted_fixed
  have hpB : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall.mpr hp.1
  have hD := lanfordUnweight_domain_of_weighted_dist hpB
  let A := lanfordReturnDerivative p
  have hFD : fderiv ℝ lanfordWeightedReturn p=A := (lanfordWeightedReturn_hasFDerivAt hD).fderiv
  refine ⟨p,hpB,?_,?_⟩
  · unfold lanfordWeightedReturn
    rw [lanfordWeightedNewton_fixed_implies_return_fixed hp.2]
    apply lp.ext
    funext n
    cases n with
    | zero => rw [lanfordWeight_zero,lanfordUnweight_zero]; ring
    | succ n => rw [lanfordWeight_tail,lanfordUnweight_tail]
  · rw [hFD]
    exact lanfordReturn_derivative_hyperbolic hpB

#print axioms lanfordReturn_derivative_hyperbolic_quantitative
#print axioms lanfordReturn_derivative_hyperbolic
#print axioms exists_lanford_hyperbolic_fixed_point

#print axioms lanfordReturn_center_column_bounds
#print axioms lanfordReturn_column_bounds

end
end FeigenbaumTangency
