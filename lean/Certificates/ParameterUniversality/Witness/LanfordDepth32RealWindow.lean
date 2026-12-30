import Witness.LanfordDepth32TubeGeometry

namespace FeigenbaumTangency
open Set Function
noncomputable section
open LanfordGrid

/-- The two arguments of the actual real return stay in the old real
interval on this wider coefficient window. -/
theorem lanford_forward_real_window {p : WienerCoeffs}
    (h₁ : (29:ℝ)/100≤lanfordWienerScale (lanfordUnweight p))
    (h₂ : lanfordWienerScale (lanfordUnweight p)≤(1:ℝ)/2)
    (hH : ‖lanfordUnweight p‖≤3) :
    let F := lanfordRealCoeffMap p
    MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
    MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  let H := lanfordUnweight p
  let a := lanfordWienerScale H
  let F := lanfordRealCoeffMap p
  have ha : 0≤a := by change (29:ℝ)/100≤a at h₁; linarith only [h₁]
  have hf : F 1= -a := by
    change lanfordRealCoeffMap p 1=_
    rw [lanfordRealCoeffMap_endpoint]
    simp only [a,H,lanfordWienerScale,lanfordUnweight_zero]
    ring
  have hA (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : |F 1*x|≤(1:ℝ)/2 := by
    rw [hf,abs_mul,abs_neg,abs_of_nonneg ha]
    exact (mul_le_of_le_one_right ha (abs_le.mpr hx)).trans h₂
  change MapsTo (fun x => F 1*x) _ _ ∧ MapsTo (fun x => F (F 1*x)) _ _
  refine ⟨fun x hx => abs_le.mp ((hA x hx).trans (by norm_num)),?_⟩
  intro x hx
  let y := F 1*x
  let z := (y^2-1)/(5/2)
  have hy : y^2≤(1:ℝ)/4 := by
    simpa only [sq_abs,show ((1:ℝ)/2)^2=1/4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg y) (hA x hx) 2
  have hz : |z|≤(2:ℝ)/5 := by
    rw [abs_le]
    dsimp only [z]
    constructor <;> linarith only [sq_nonneg y,hy]
  have hzt := hz.trans (by norm_num : (2:ℝ)/5≤1)
  have ht := wienerEval_tail_identity hzt H
  have htail := (wienerEval_abs_le hzt (wienerTail H)).trans ((wienerTail_norm_le H).trans hH)
  have hm : |z*wienerEval z (wienerTail H)|≤((2:ℝ)/5)*3 := by
    rw [abs_mul]
    exact mul_le_mul hz htail (abs_nonneg _) (by norm_num)
  have hH0 : (129:ℝ)/100≤H 0 := by
    change (29:ℝ)/100≤H 0-1 at h₁
    linarith only [h₁]
  have hEval0 : 0≤wienerEval z H := by
    linarith only [ht,hH0,(abs_le.mp hm).1]
  have hEval3 : wienerEval z H≤3 := (le_abs_self _).trans ((wienerEval_abs_le hzt H).trans hH)
  have hmul : y^2*wienerEval z H≤(1:ℝ)/4*3 :=
    mul_le_mul hy hEval3 hEval0 (by positivity)
  change (1-y^2*wienerEval z H)∈Icc (-1:ℝ) 1
  exact ⟨by linarith only [hmul],by linarith only [mul_nonneg (sq_nonneg y) hEval0]⟩

/-- Local equality of input maps transports through the actual real
return when both evaluations lie in the comparison interval. -/
theorem normalizedRealReturn_congr_on_old {F G : ℝ→ℝ}
    (h : EqOn F G (Icc (-1:ℝ) 1))
    (h₁ : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (h₂ : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1)) :
    EqOn (normalizedRealReturn F) (normalizedRealReturn G) (Icc (-1:ℝ) 1) := by
  intro x hx
  have h0 : F 1=G 1 := h (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1)
  have hOuter : F (F 1*x)=G (F 1*x) := h (h₁ hx)
  have hInner : F (F (F 1*x))=G (F (F 1*x)) := h (h₂ hx)
  unfold normalizedRealReturn
  rw [←h0,hInner,hOuter]

namespace LanfordGrid.Depth32

/-- On all twenty-four stored midpoint input balls the old real
interval suffices for both evaluations of the return. -/
theorem midpoint_real_window {k : ℕ} (hk : k<24) {p : WienerCoeffs}
    (hp : ‖p-Path.middle.center k‖≤(Path.middle.radius k:ℝ)/(unit:ℝ)) :
    let F := lanfordRealCoeffMap p
    MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) ∧
    MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  let t : ForwardGridTube := ⟨Path.middle.row k,Path.middle.radius k⟩
  have ht : t.Contains p := hp
  have hlo : 29*unit≤100*t.a-10*t.error := by
    dsimp [t,ForwardGridTube.a]
    interval_cases k <;> decide +kernel
  have hhi : 100*t.a+10*t.error≤50*unit := by
    dsimp [t,ForwardGridTube.a]
    interval_cases k <;> decide +kernel
  have hOuter : t.input.size≤3*unit := by
    dsimp [t,ForwardGridTube.input]
    interval_cases k <;> decide +kernel
  have hlo' : 29*(unit:ℝ)≤100*(t.a:ℝ)-10*(t.error:ℝ) := by exact_mod_cast hlo
  have hhi' : 100*(t.a:ℝ)+10*(t.error:ℝ)≤50*(unit:ℝ) := by exact_mod_cast hhi
  have hLo : (29:ℝ)/100≤(t.a:ℝ)/(unit:ℝ)-((t.error:ℝ)/(unit:ℝ))/10 := by
    rw [div_div,mul_comm (unit:ℝ),←div_div,←sub_div]
    apply (le_div_iff₀ unitR_pos).2
    linarith only [hlo']
  have hHi : (t.a:ℝ)/(unit:ℝ)+((t.error:ℝ)/(unit:ℝ))/10≤(1:ℝ)/2 := by
    rw [div_div,mul_comm (unit:ℝ),←div_div,←add_div]
    apply (div_le_iff₀ unitR_pos).2
    linarith only [hhi']
  have hdiff := abs_le.mp (t.scale_difference ht)
  have hN := Ball.guard_norm (t.input_sound ht) hOuter
  exact lanford_forward_real_window (by linarith only [hLo,hdiff.1]) (by linarith only [hHi,hdiff.2])
    (by norm_num at hN ⊢; exact hN)

end LanfordGrid.Depth32
#print axioms lanford_forward_real_window
#print axioms normalizedRealReturn_congr_on_old
#print axioms LanfordGrid.Depth32.midpoint_real_window

end
end FeigenbaumTangency
