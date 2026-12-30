import NT.StatisticsAndLearning.Interpolation.Calibration
import NT.StatisticsAndLearning.Interpolation.Precision

namespace EMC

open Filter Set
open scoped Topology NNReal

noncomputable section

def testSize (u : ℕ) : ℕ := u+1
def coarse (u : ℕ) : ℕ := testSize u ^ 2
def refined (eta : ℝ) (u : ℕ) : ℕ := ⌊(1+eta)*(coarse u:ℝ)+1/2⌋₊

instance (u : ℕ) : NeZero (coarse u) :=
  ⟨by unfold coarse testSize; positivity⟩

theorem coarse_le_refined {eta : ℝ} (h : 0<eta) (u : ℕ) :
    coarse u≤refined eta u := by
  unfold refined
  exact Nat.le_floor (by nlinarith [mul_nonneg h.le (show 0≤(coarse u:ℝ) by positivity)])

theorem refined_pos {eta : ℝ} (h : 0<eta) (u : ℕ) : 0<refined eta u :=
  (NeZero.pos (coarse u)).trans_le (coarse_le_refined h u)

theorem coarse_atTop : Tendsto coarse atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with u hu
  unfold coarse testSize
  nlinarith

theorem refined_atTop {eta : ℝ} (h : 0<eta) : Tendsto (refined eta) atTop atTop :=
  tendsto_atTop.2 (fun a=>(tendsto_atTop.1 coarse_atTop a).mono
    (fun u hu=>hu.trans (coarse_le_refined h u)))

def widthRatio (eta : ℝ) (u : ℕ) : ℝ := (width (refined eta u):ℝ)/(width (coarse u):ℝ)

theorem widthRatio_limit {eta : ℝ} (h : 0<eta) : Tendsto (widthRatio eta) atTop (𝓝 (1+eta)) := by
  have hK : Tendsto (fun u=>(coarse u:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp coarse_atTop
  have hI : Tendsto (fun u=>(1:ℝ)/(coarse u:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hK
  have hl : Tendsto (fun u=>1+eta-(1/2)*(1/(coarse u:ℝ))) atTop (𝓝 (1+eta)) := by
    simpa only [one_div,mul_zero,sub_zero] using (tendsto_const_nhds (x:=1+eta)).sub (hI.const_mul ((2:ℝ)⁻¹))
  have hr : Tendsto (fun u=>1+eta+(1/2)*(1/(coarse u:ℝ))) atTop (𝓝 (1+eta)) := by
    simpa only [one_div,mul_zero,add_zero] using (tendsto_const_nhds (x:=1+eta)).add (hI.const_mul ((2:ℝ)⁻¹))
  have he (u : ℕ) : widthRatio eta u=(refined eta u:ℝ)/(coarse u:ℝ) := by
    unfold widthRatio width
    push_cast
    field_simp [(k_real_pos (coarse u)).ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
  · intro u
    rw [he]
    have hP := k_real_pos (coarse u)
    apply (le_div_iff₀ hP).mpr
    have hF := Nat.lt_floor_add_one ((1+eta)*(coarse u:ℝ)+1/2)
    change _ < (refined eta u:ℝ)+1 at hF
    field_simp [hP.ne']
    linarith only [hF]
  · intro u
    rw [he]
    have hP := k_real_pos (coarse u)
    apply (div_le_iff₀ hP).mpr
    have hF : (refined eta u:ℝ)≤(1+eta)*(coarse u:ℝ)+1/2 :=
      Nat.floor_le (by positivity)
    field_simp [hP.ne']
    linarith only [hF]

def sampleRatio (u : ℕ) : ℝ := (testSize u:ℝ)/(width (coarse u):ℝ)

theorem sampleRatio_pos (u : ℕ) : 0<sampleRatio u := by
  have h : 0<(testSize u:ℝ) := by unfold testSize; positivity
  exact div_pos h (width_real_pos _)

theorem sampleRatio_zero : Tendsto sampleRatio atTop (𝓝 0) := by
  have ht : Tendsto (fun u=>(testSize u:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h := (tendsto_inv_atTop_zero.comp ht).const_mul (1/2:ℝ)
  rw [mul_zero] at h
  refine h.congr (fun u=>?_ )
  change (1/2)*((testSize u:ℝ)⁻¹)=sampleRatio u
  unfold sampleRatio width coarse
  push_cast
  have hp : (testSize u:ℝ)≠0 := by unfold testSize; positivity
  field_simp [hp]

theorem fractional_complexity_limit {eta : ℝ} (h : 0<eta) :
    Tendsto (fun u=>(effectiveComplexity true (refined eta u):ℝ)/
      (effectiveComplexity true (coarse u):ℝ)) atTop (𝓝 (1+eta)) := by
  obtain ⟨r,hr,he⟩ := threshold_exists
  haveI (u : ℕ) : NeZero (refined eta u) := ⟨(refined_pos h u).ne'⟩
  have hc := complexity_calibration hr he coarse_atTop
  have hf := complexity_calibration hr he (refined_atTop h)
  have hR : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  have hfC := hf.div hc hR
  have hConv := hfC.mul (widthRatio_limit h)
  rw [div_self hR,one_mul] at hConv
  refine hConv.congr (fun u=>?_ )
  have h0 := (width_real_pos (coarse u)).ne'
  have h1 := (width_real_pos (refined eta u)).ne'
  have hE : (effectiveComplexity true (coarse u):ℝ)≠0 := by
    have he := complexity_lower true (coarse u)
    exact_mod_cast (show effectiveComplexity true (coarse u)≠0 by omega)
  simp only [Pi.div_apply,widthRatio]
  field_simp [h0,h1,hE]

def riskDifference (eta : ℝ) (u : ℕ) : ℝ :=
  (testRisk true (refined eta u) (testSize u) -
    testRisk true (coarse u) (testSize u))/sampleRatio u

theorem fractional_test_limit {eta : ℝ} (h : 0<eta) :
    Tendsto (riskDifference eta) atTop (𝓝 (eta/(8*(1+eta)))) := by
  haveI (u : ℕ) : NeZero (refined eta u) := ⟨(refined_pos h u).ne'⟩
  let q := sampleRatio
  let r := widthRatio eta
  let Q (u : ℕ) := (testSize u:ℝ)/(width (refined eta u):ℝ)
  let F (u : ℕ) := (1-(r u)⁻¹)/8
  have hP (u : ℕ) : 0<r u := div_pos (width_real_pos _) (width_real_pos _)
  have hQ (u : ℕ) : Q u=q u*(r u)⁻¹ := by
    unfold Q q r sampleRatio widthRatio
    field_simp [(width_real_pos (coarse u)).ne',(width_real_pos (refined eta u)).ne']
  have hC : (1+eta:ℝ)≠0 := by linarith
  have hR : Tendsto (fun u=>(r u)⁻¹) atTop (𝓝 (1+eta)⁻¹) :=
    (widthRatio_limit h).inv₀ hC
  have hF : Tendsto F atTop (𝓝 (eta/(8*(1+eta)))) := by
    have hF := ((tendsto_const_nhds (x:=1)).sub hR).div_const 8
    have he : (1-(1+eta)⁻¹)/8=eta/(8*(1+eta)) := by field_simp [hC]; ring
    rwa [he] at hF
  let err (u : ℕ) := q u*(1+((r u)⁻¹)^2)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [zero_mul] using sampleRatio_zero.mul ((tendsto_const_nhds (x:=1)).add (hR.pow 2))
  have hE (u : ℕ) : |riskDifference eta u-F u|≤err u := by
    let R := testRisk true (coarse u) (testSize u)
    let S := testRisk true (refined eta u) (testSize u)
    have hC' : |R-(1/2-q u/8)|≤(q u)^2 := by
      simpa [R,q,sampleRatio,div_div,mul_comm] using test_precision true (k:=coarse u) (m:=testSize u)
    have hR' : |S-(1/2-Q u/8)|≤(Q u)^2 := by
      simpa [S,Q,div_div,mul_comm] using test_precision true (k:=refined eta u) (m:=testSize u)
    have hp : 0<q u := sampleRatio_pos u
    change |(S-R)/q u-F u|≤err u
    have he : (S-R)/q u-F u=((S-(1/2-Q u/8))-(R-(1/2-q u/8)))/q u := by
      unfold F
      rw [hQ u]
      field_simp [hp.ne']
      <;> ring
    rw [he,abs_div,abs_of_nonneg hp.le]
    refine (div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add hR' hC')) hp.le).trans_eq ?_
    unfold err
    rw [hQ u]
    field_simp [hp.ne']
    <;> ring
  have hZ : Tendsto (fun u=>riskDifference eta u-F u) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using herr.neg) herr
      (fun u=>(abs_le.mp (hE u)).1) (fun u=>(abs_le.mp (hE u)).2)
  simpa only [sub_add_cancel,zero_add] using hZ.add hF

theorem arbitrary_fractional_reversal {eta : ℝ} (h : 0<eta) :
    ∀ᶠ u in atTop, effectiveComplexity true (coarse u)<effectiveComplexity true (refined eta u) ∧
      testRisk true (coarse u) (testSize u)<testRisk true (refined eta u) (testSize u) := by
  have hc := (fractional_complexity_limit h).eventually (Ioi_mem_nhds (show (1:ℝ)<1+eta by linarith))
  have ht := (fractional_test_limit h).eventually (Ioi_mem_nhds
    (show (0:ℝ)<eta/(8*(1+eta)) by positivity))
  filter_upwards [hc,ht] with u hu ht
  have hE : 0<(effectiveComplexity true (coarse u):ℝ) := by
    have he := complexity_lower true (coarse u)
    exact_mod_cast (show 0<effectiveComplexity true (coarse u) by omega)
  have ha : (1:ℝ)<(effectiveComplexity true (refined eta u):ℝ)/(effectiveComplexity true (coarse u):ℝ) := hu
  have hb := (lt_div_iff₀ hE).1 ha
  rw [one_mul] at hb
  refine ⟨by exact_mod_cast hb,?_⟩
  have ht' : 0 < (testRisk true (refined eta u) (testSize u) -
    testRisk true (coarse u) (testSize u))/sampleRatio u := ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sampleRatio_pos u)).1 ht')

#print axioms fractional_complexity_limit
#print axioms fractional_test_limit
#print axioms arbitrary_fractional_reversal
end
end EMC
