import Witness.LanfordWeakNonlinearJet
import Witness.LanfordSignedCurveJetChart

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 1100000 in
/-- In the actual signed time family the first nonlinear return differs
from the linearized return by fourth order in time in the third jets. -/
theorem LanfordBranchSetup.signed_family_first_return_fourth_order_error
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (D : AnalyticQuadraticConjugateData F v b Φ) :
    let G := oddQuadraticConjugate F v Φ
    ∃ K≥0, ∀ᶠ t in 𝓝 (0:ℝ), ∃ h d : oldSmoothEvenDirections,
      EqOn h.val (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1) ∧
      EqOn d.val (fun x => finiteNormalizedTimeReturn G 1 t x-normalizedRealReturn F x) (Icc (-1) 1) ∧
      ‖oldRealJetDense 3 d-B.realJetLinearReturn 3 (oldRealJetDense 3 h)‖≤K*t^4 := by
  obtain ⟨ε,hε,K,hK,hRet⟩ := B.real_nonlinear_return_weak_jet_error
  obtain ⟨H,hH,he,hz,M,hM,_,_,hEq,_,hR⟩ := B.signed_family_uniform_quadratic_jet D 4
  let w := timeJetDirection H hH he hz
  let z := (oldRealJetDense 4 (w 2 0) : OldRealFullJets 4)
  let C := ‖z‖/2+M
  let I := Icc (-1:ℝ) 1
  let G := oddQuadraticConjugate F v Φ
  have hC : 0≤C := by dsimp [C]; positivity
  have hIn (t : ℝ) (ht : |t|≤1) : ‖oldRealJetDense 4 (w 0 t)‖≤C*t^2 := by
    let x := (oldRealJetDense 4 (w 0 t) : OldRealFullJets 4)
    have h₁ := norm_add_le (x-(t^2/2) • z) ((t^2/2) • z)
    rw [sub_add_cancel] at h₁
    have h₂ : M*|t|^3≤M*t^2 := by
      rw [←sq_abs t,pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) ht) hM
    have h₃ : ‖x-(t^2/2) • z‖≤M*t^2 := by
      have he : x-(t^2/2) • z =
          ((oldRealJetDense 4 (w 0 t)-(t^2/2) • oldRealJetDense 4 (w 2 0)) : OldRealFullJets 4) := rfl
      rw [he]
      exact (hR t ht).trans h₂
    refine h₁.trans ((add_le_add h₃ le_rfl).trans_eq ?_)
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg t) (by norm_num : (0:ℝ)≤2))]
    dsimp [C]
    ring
  have htlim : Tendsto (fun t : ℝ => C*t^2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C*t^2) := continuous_const.mul (continuous_id.pow _)
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using hc.continuousAt.tendsto (x:=0)
  refine ⟨K*C^2,mul_nonneg hK (sq_nonneg _),?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one,htlim.eventually (gt_mem_nhds hε),hEq] with t ht hsmall heq
  have ht' : |t|≤1 := (show |t|<1 by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using ht).le
  let f := w 0 t
  have hNorm : ‖oldRealJetDense 4 f‖≤C*t^2 := hIn t ht'
  obtain ⟨hMap,d,hD,hR'⟩ := hRet f (hNorm.trans hsmall.le)
  refine ⟨f,d,heq,?_,?_⟩
  · let g := F+f.val
    have hIn : EqOn (normalizeCriticalValue (G t)) g I := by
      intro x hx
      have he' : f.val x=normalizeCriticalValue (G t) x-F x := heq hx
      change normalizeCriticalValue (G t) x=F x+f.val x
      linarith only [he']
    have hScale : MapsTo (fun x => g 1*x) I I := by
      intro x hx
      apply abs_le.mp
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans
        (abs_le.mpr (hMap (by norm_num [I])))
    have hRet' := normalizedRealReturn_eqOn_preserved (by norm_num [I] : (1:ℝ)∈I) hScale hMap hIn
    intro x hx
    rw [hD]
    change normalizedRealReturn g x-normalizedRealReturn F x =
      ((normalizedRealReturn^[1]) (normalizeCriticalValue (G t))) x-normalizedRealReturn F x
    rw [iterate_one,hRet' hx]
  · exact hR'.trans (by
      calc
        _ ≤ K*(C*t^2)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) hK
        _ = _ := by ring)

#print axioms LanfordBranchSetup.signed_family_first_return_fourth_order_error
end
end FeigenbaumTangency
