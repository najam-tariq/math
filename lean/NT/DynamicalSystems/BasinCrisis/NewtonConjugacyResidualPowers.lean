import NT.DynamicalSystems.BasinCrisis.NewtonConjugacyMixedBound

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem conjugacy_sum_budget {K e d E : ℝ} (hK : 2 ≤ K) (he : 0 ≤ e) (hd : 0 ≤ d) (hE : 0 ≤ E) :
    let W := E+e*d
    ((K^46*e)*(K*E)+(K^130*W)*(K*e))+
      (K^2*(4*E*(K^46*e)+2*e*(K^130*W))+(K^15*d)*(2*e*(K^46*e)))+
      (K*(K^49*e)*(K^134*W)+K*(K^49*e)^2*d) ≤ K^188*(e*W) := by
  intro W
  let H := K^184*(e*W)
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hW : 0 ≤ W := add_nonneg hE (mul_nonneg he hd)
  have hWE : E ≤ W := le_add_of_nonneg_right (mul_nonneg he hd)
  have hWd : e*d ≤ W := le_add_of_nonneg_left hE
  have hH : 0 ≤ H := mul_nonneg (pow_nonneg hK₀ 184) (mul_nonneg he hW)
  have inc {n : ℕ} (hn : n ≤ 184) {x : ℝ} (hx : 0 ≤ x) (hxW : x ≤ W) :
      K^n*(e*x) ≤ H :=
    mul_le_mul (pow_le_pow_right₀ hK₁ hn) (mul_le_mul_of_nonneg_left hxW he) (mul_nonneg he hx)
      (pow_nonneg hK₀ 184)
  have h47 := inc (n:=47) (by decide) hE hWE
  have h48 := inc (n:=48) (by decide) hE hWE
  have h131 := inc (n:=131) (by decide) hW le_rfl
  have h132 := inc (n:=132) (by decide) hW le_rfl
  have h61 := inc (n:=61) (by decide) (mul_nonneg he hd) hWd
  have h99 := inc (n:=99) (by decide) (mul_nonneg he hd) hWd
  have hA : (K^46*e)*(K*E)+(K^130*W)*(K*e) ≤ 2*H := by
    rw [show (K^46*e)*(K*E)+(K^130*W)*(K*e) = K^47*(e*E)+K^131*(e*W) by ring]
    linarith only [h47,h131]
  have hB : K^2*(4*E*(K^46*e)+2*e*(K^130*W))+(K^15*d)*(2*e*(K^46*e)) ≤ 8*H := by
    rw [show K^2*(4*E*(K^46*e)+2*e*(K^130*W))+(K^15*d)*(2*e*(K^46*e)) =
      4*(K^48*(e*E))+2*(K^132*(e*W))+2*(K^61*(e*(e*d))) by ring]
    linarith only [h48,h132,h61]
  have hT : K*(K^49*e)*(K^134*W)+K*(K^49*e)^2*d ≤ 2*H := by
    rw [show K*(K^49*e)*(K^134*W)+K*(K^49*e)^2*d = H+K^99*(e*(e*d)) by unfold H; ring]
    linarith only [h99]
  have hFour : (16:ℝ) ≤ K^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hK 4
    norm_num at h
    exact h
  calc
    _ ≤ 16*H := by linarith only [hH,hA,hB,hT]
    _ ≤ K^4*H := mul_le_mul_of_nonneg_right hFour hH
    _ = _ := by unfold H; ring

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 3100 in
/-- Power budget for the mixed conjugacy residual. Both quadratic
terms retain one factor of the common old defect budget. -/
theorem newton_conjugacy_mixed_mesh_powers
    {s α β μ ν μ' ν' r K d E e C : ℝ}
    {I : NewtonConjugacyData s α μ ν} {J : NewtonConjugacyData s β μ' ν'}
    (hI : NewtonConjugacyReads I) (hJ : NewtonConjugacyReads J)
    (hp : I.coeff.NewtonTopRows (newtonFast α I.fast) (newtonCohomology s α) I.p)
    (hq : J.coeff.NewtonTopRows (newtonFast β J.fast) (newtonCohomology s β) J.p)
    (z : fourierStrip s) (hK : 2 ≤ K) (he : 0 ≤ e) (he₁ : e ≤ 1/4) (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hCK : 25*C ≤ K)
    (A : NewtonDeckAmbient) (c : NewtonParameterizedState)
    (hIG : I.G = A.G) (hJG : J.G = A.G) (hID : I.D = A.first) (hJD : J.D = A.first)
    (hBall : Metric.closedBall c r ⊆ A.tube)
    (hx : I.bareOld z ∈ Metric.closedBall c (r-K^49*e))
    (hy : J.bareOld z ∈ Metric.closedBall c (r-K^49*e))
    (hHB : ∀ x ∈ Metric.closedBall c r, ‖A.second x‖ ≤ C)
    (hEntries : ∀ x ∈ Metric.closedBall c r, ∀ i j,
      ‖fderiv ℂ (A.hessianEntry (newtonAmbientBasis i) (newtonAmbientBasis j)) x‖ ≤ C)
    (hb : ‖I.bareOld z-J.bareOld z‖ ≤ d)
    (hw : ‖I.stepIncrement z‖ ≤ K^49*e) (hv : ‖J.stepIncrement z‖ ≤ K^49*e)
    (hwv : ‖I.stepIncrement z-J.stepIncrement z‖ ≤ K^134*(E+e*d))
    (hu : ‖newtonDirectionAt I.p z‖ ≤ K^46*e) (hvo : ‖newtonDirectionAt J.p z‖ ≤ K^46*e)
    (hdiff : ‖newtonDirectionAt I.p z-newtonDirectionAt J.p z‖ ≤ K^130*(E+e*d))
    (hA : ‖I.omittedTangentColumn z-J.omittedTangentColumn z‖ ≤ K*E)
    (hB : ‖J.omittedTangentColumn z‖ ≤ K*e)
    (hS : ‖I.oldScaleDefect z‖ ≤ e) (hSo : ‖J.oldScaleDefect z‖ ≤ e)
    (hSD : ‖I.oldScaleDefect z-J.oldScaleDefect z‖ ≤ E)
    (hF : ‖I.shiftedSlowVector z‖ ≤ K^2) (hFD : ‖I.shiftedSlowVector z-J.shiftedSlowVector z‖ ≤ K^15*d) :
    ‖I.newDefect z-J.newDefect z‖ ≤ K^188*(e*(E+e*d)) := by
  have hCk : C ≤ K := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hM : 0 ≤ K^49*e := mul_nonneg (pow_nonneg hK₀ 49) he
  have h := newton_actual_conjugacy_mixed_on_ball hI hJ hp hq z (hS.trans he₁) (hSo.trans he₁)
    A c hIG hJG hID hJD hBall hC hC hx hy hw hv hHB hEntries
  apply h.trans
  dsimp only
  apply le_trans _ (conjugacy_sum_budget hK he hd hE)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact add_le_add (mul_le_mul hu hA (norm_nonneg _) (mul_nonneg (pow_nonneg hK₀ 46) he))
      (mul_le_mul hdiff hB (norm_nonneg _) (by positivity))
  · refine add_le_add (mul_le_mul hF (add_le_add ?_ ?_) (by positivity) (sq_nonneg K)) ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hSD (by norm_num)) hu (norm_nonneg _) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hSo (by norm_num)) hdiff (norm_nonneg _) (by positivity)
    · exact mul_le_mul hFD (mul_le_mul (mul_le_mul_of_nonneg_left hSo (by norm_num)) hvo
        (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hCk hM) hwv (norm_nonneg _) (by positivity)) ?_
    exact mul_le_mul (mul_le_mul hCK (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) hK₀)
      hb (norm_nonneg _) (mul_nonneg hK₀ (sq_nonneg _))

#print axioms newton_conjugacy_mixed_mesh_powers

end
end CoupledNewtonData
end BasinCrisis
