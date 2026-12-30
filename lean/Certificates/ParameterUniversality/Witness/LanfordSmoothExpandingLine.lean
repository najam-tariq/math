import Witness.LanfordJetDoeblin
import Witness.LanfordSpectralCompactControl
import Witness.LanfordActualHyperbolicity
import Witness.LanfordRealTangentBridge

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem old_interval_jet_germ_eq {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (he : EqOn f g (Icc (-1:ℝ) 1)) (n : ℕ) :
    EqOn (iteratedDeriv n f) (iteratedDeriv n g) (Icc (-1:ℝ) 1) := by
  have hn : (n:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hc : IsClosed {x | iteratedDeriv n f x=iteratedDeriv n g x} :=
    isClosed_eq (hf.continuous_iteratedDeriv n hn) (hg.continuous_iteratedDeriv n hn)
  have hh : Ioo (-1:ℝ) 1 ⊆ {x | iteratedDeriv n f x=iteratedDeriv n g x} := by
    intro x hx
    have he' : f =ᶠ[𝓝 x] g := (he.mono Ioo_subset_Icc_self).eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hx)
    exact he'.iteratedDeriv_eq n
  have h := closure_minimal hh hc
  rwa [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at h

theorem oldRealJetDense_eq_of_eqOn (n : ℕ) (f g : oldSmoothEvenDirections)
    (h : EqOn f.val g.val (Icc (-1:ℝ) 1)) :
    oldRealJetDense n f=oldRealJetDense n g := by
  apply Subtype.ext
  funext j
  ext x
  exact old_interval_jet_germ_eq f.property.1 g.property.1 h j.val x.2

theorem oldCoeffDirection_exists_smooth (v : WienerCoeffs) :
    ∃ g : oldSmoothEvenDirections,
      EqOn g.val (lanfordRealCoeffDirection v) (Icc (-1:ℝ) 1) := by
  obtain ⟨G,hG,he,hraw⟩ := lanfordRawMap_exists_smooth_even_extension
    (u:=v 0) (wiener_abs_tail_summable v)
  let g := fun x => G x-1
  have hg : ContDiff ℝ shapeSmoothOrder g := hG.sub contDiff_const
  have hge : Function.Even g := fun x => by dsimp [g]; rw [he]
  have hg0 : g 0=0 := by
    dsimp [g]
    rw [(hraw 0 (by norm_num)).eq_of_nhds]
    simp [lanfordRawMap]
  refine ⟨⟨g,hg,hge,hg0⟩,fun x hx => ?_⟩
  change G x-1=lanfordWienerRealMap (lanfordUnweight v) x-1
  rw [(hraw x hx).eq_of_nhds,lanfordUnweight_real_old (abs_le.mpr hx)]

theorem oldCoeffMap_germ {v : WienerCoeffs} {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    lanfordRawMap (v 0) (fun j => v (j+1)) =ᶠ[𝓝 x] lanfordRealCoeffMap v := by
  let z := fun y : ℝ => (y^2-1)/(5/2)
  have hsq : x^2≤1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  have hz : |z x|<1 := by
    dsimp [z]
    rw [abs_lt]
    exact ⟨by linarith only [sq_nonneg x],by linarith only [hsq]⟩
  have hZ : Continuous (fun y => |z y|) := (((continuous_id.pow 2).sub continuous_const).div_const _).abs
  filter_upwards [(isOpen_lt hZ continuous_const).mem_nhds hz] with y hy
  change lanfordRawMap (v 0) (fun n => v (n+1)) y=1-y^2*wienerEval (z y) (lanfordUnweight v)
  rw [lanfordUnweight_eval hy.le]
  rfl

theorem oldCoeffDirection_one (v : WienerCoeffs) : lanfordRealCoeffDirection v 1= -(v 0/10) := by
  unfold lanfordRealCoeffDirection lanfordRealCoeffMap lanfordWienerRealMap lanfordWienerSquaredEval
  rw [one_pow,sub_self,zero_div,wienerEval_zero_arg,lanfordUnweight_zero,one_mul]
  ring

theorem lanford_expanding_vector_head_ne_zero {p e : WienerCoeffs} {lam : ℝ}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hLam : (7:ℝ)/2≤lam) (he : e≠0) (hE : lanfordReturnDerivative p e=lam • e) :
    e 0≠0 := by
  intro hzero
  let L := wienerTailCLM.comp (lanfordReturnDerivative p)
  have hcol (j : ℕ) : ‖L (wienerMonomial j 1)‖≤(7:ℝ)/10 :=
    (lanfordReturn_column_bounds hp j).2
  have h := norm_le_of_wiener_columns L hcol e
  have hTail : ‖e‖=‖wienerTail e‖ := by
    rw [wiener_norm_tail_eq e,wiener_norm_eq (wienerTail e),hzero,abs_zero,zero_add]
    rfl
  change ‖wienerTailCLM (lanfordReturnDerivative p e)‖≤_ at h
  rw [hE,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [hLam]),
    wienerTailCLM_apply,←hTail] at h
  have hp' := mul_le_mul_of_nonneg_right hLam (norm_nonneg e)
  have hPos := norm_pos_iff.mpr he
  linarith only [h,hp',hPos]

/-- The analytic expanding eigenvalue survives in the
completed smooth operator. Its lifted vector is detected
by evaluation at the physical endpoint. -/
theorem exists_lanford_completed_real_expanding_eigenline :
    ∃ p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (lam : ℝ) (e : WienerCoeffs) (v : CompletedOldRealJets 4),
          (7:ℝ)/2≤lam ∧ e 0≠0 ∧ lanfordReturnDerivative p e=lam • e ∧
          v≠0 ∧ B.realJetLinearReturn 4 v=lam • v ∧
          ∃ g : oldSmoothEvenDirections,
            EqOn g.val (lanfordRealCoeffDirection e) (Icc (-1:ℝ) 1) ∧ v=oldRealJetDense 4 g := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,_,_⟩ := exists_lanford_real_fixed_point_certified
  have hpB : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall.mpr hp
  have hpO := lanford_certified_fixed_point_mem_open_ball hpB hFix
  obtain ⟨ell,e,lam,hLam,hLE,_,hEigen,_,_,_⟩ := lanfordReturn_derivative_hyperbolic hpB
  have he : e≠0 := by intro h; rw [h,map_zero] at hLE; exact zero_ne_one hLE
  have he0 := lanford_expanding_vector_head_ne_zero hpB hLam he hEigen
  obtain ⟨g,hG⟩ := oldCoeffDirection_exists_smooth e
  let pmap := lanfordRealCoeffMap p
  let edir := lanfordRealCoeffDirection e
  have hLocal (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : F =ᶠ[𝓝 x] pmap :=
    (B.agrees_near_old x hx).trans (oldCoeffMap_germ hx)
  have hF_eq (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : F x=pmap x :=
    (hLocal x hx).eq_of_nhds
  have hT : EqOn (normalizedRealReturnTangent F g.val)
      (normalizedRealReturnTangent pmap edir) (Icc (-1:ℝ) 1) := by
    intro x hx
    have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
    have hU := B.real_tangent_inner_maps.1 hx
    have hV := B.real_tangent_inner_maps.2 hx
    have hEq1 := hF_eq 1 h1
    have hEqU := hF_eq _ hU
    have hEqV := hF_eq _ hV
    have hDJU := (hLocal _ hU).deriv_eq
    have hDJV := (hLocal _ hV).deriv_eq
    have hG1 := hG h1
    have hGU := hG hU
    have hGV := hG hV
    rw [normalizedRealReturnTangent_apply,normalizedRealReturnTangent_apply]
    dsimp only
    rw [hG1,hGU,hGV,hDJU,hDJV]
    unfold normalizedRealReturn
    dsimp only at hEqU hEqV ⊢
    rw [hEqV,hEqU,hEq1]
  have hSc (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
      lanfordRealCoeffDirection (lam • e) x=lam*lanfordRealCoeffDirection e x := by
    have h := abs_le.mpr hx
    rw [←lanfordRealCoeffDirectionCLM_apply _ h,map_smul,smul_eq_mul,lanfordRealCoeffDirectionCLM_apply]
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
        B.branch.critical_value B.real_scale_ne_zero
  have hGexp : EqOn (A g).val (lam • g).val (Icc (-1:ℝ) 1) := by
    intro x hx
    change normalizedRealReturnTangent F g.val x=lam*g.val x
    have ht := hT hx
    rw [←lanfordReturnDerivative_real_intertwines hpO e (abs_le.mpr hx),
        hEigen,hSc x hx] at ht
    exact ht.trans (congrArg (fun y : ℝ => lam*y) (hG hx).symm)
  let v := oldRealJetDense 4 g
  have hv : v≠0 := by
    intro h
    let x : OldRealInterval := ⟨1,by norm_num⟩
    have heq := congrArg (fun v : CompletedOldRealJets 4 => ((v:OldRealFullJets 4) 0) x) h
    change iteratedDeriv 0 g.val 1=0 at heq
    rw [iteratedDeriv_zero,hG (show (1:ℝ)∈Icc (-1:ℝ) 1 by norm_num),oldCoeffDirection_one] at heq
    exact he0 (by linarith only [heq])
  have hV : B.realJetLinearReturn 4 v=lam • v := by
    rw [show v=oldRealJetDense 4 g from rfl,B.realJetLinearReturn_dense,←map_smul]
    exact oldRealJetDense_eq_of_eqOn 4 (A g) (lam • g) hGexp
  exact ⟨p,hpB,hFix,F,a,ψ,W,U,q,B,lam,e,v,hLam,he0,hEigen,hv,hV,g,hG,rfl⟩

set_option maxHeartbeats 1000000 in
/-- Every real eigenspace of the extended return outside
the numeric strong bound is finite-dimensional. -/
theorem LanfordBranchSetup.realJetLinearReturn_eigenspace_finiteDimensional
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    {lam : ℝ} (hLam : (3:ℝ)/5 < |lam|) :
    FiniteDimensional ℝ (realJetEigenspace (X:=CompletedOldRealJets 4) (B.realJetLinearReturn 4).toLinearMap lam) := by
  obtain ⟨C,hC,h⟩ := B.realJetLinearReturn_strong_weak H
  have hUc : UniformContinuous (oldRealLowerProjection : CompletedOldRealJets 4 → OldRealJetTuple) :=
    (LipschitzWith.of_dist_le_mul (K:=1) (fun x y => by
      rw [NNReal.coe_one,one_mul]
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro j
      change dist ((x:OldRealFullJets 4) j.castSucc) ((y:OldRealFullJets 4) j.castSucc)≤
        dist (x:OldRealFullJets 4) (y:OldRealFullJets 4)
      exact dist_le_pi_dist _ _ _)).uniformContinuous
  exact @finiteDimensional_eigenspace_of_compact_weak (CompletedOldRealJets 4) OldRealJetTuple
    inferInstance inferInstance inferInstance inferInstance
    (B.realJetLinearReturn 4).toLinearMap oldRealLowerProjection.toLinearMap
    oldRealLowerProjection_isCompactOperator hUc (3/5) C lam hC hLam h

#print axioms LanfordBranchSetup.realJetLinearReturn_eigenspace_finiteDimensional

#print axioms exists_lanford_completed_real_expanding_eigenline

end
end FeigenbaumTangency
