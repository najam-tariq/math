import Witness.LanfordDepth32RealWindow

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section
open LanfordGrid

/-- Both nested arguments at any nonzero old-interval point lie strictly
inside the comparison interval and remain nonzero. -/
def StrictOldReturnWindow (F : ℝ → ℝ) : Prop :=
  F 1 ≠ 0 ∧ ∀ x ∈ Icc (-1:ℝ) 1, x ≠ 0 →
    F 1*x ∈ Ioo (-1:ℝ) 1 ∧ F (F 1*x) ∈ Ioo (0:ℝ) 1

theorem lanford_forward_strict_real_window {p : WienerCoeffs}
    (h₁ : (29:ℝ)/100≤lanfordWienerScale (lanfordUnweight p))
    (h₂ : lanfordWienerScale (lanfordUnweight p)≤(1:ℝ)/2)
    (hH : ‖lanfordUnweight p‖≤3) :
    StrictOldReturnWindow (lanfordRealCoeffMap p) := by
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
  have ha0 : 0 < a := by change (29:ℝ)/100 ≤ a at h₁; linarith only [h₁]
  change F 1 ≠ 0 ∧ _
  refine ⟨by rw [hf]; exact neg_ne_zero.mpr ha0.ne',?_⟩
  intro x hx hx0
  have hu := abs_lt.mp ((hA x hx).trans_lt (by norm_num : (1:ℝ)/2 < 1))
  refine ⟨⟨hu.1,hu.2⟩,?_⟩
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
  have hEval0 : 0 < wienerEval z H := by
    linarith only [ht,hH0,(abs_le.mp hm).1]
  have hEval3 : wienerEval z H≤3 := (le_abs_self _).trans ((wienerEval_abs_le hzt H).trans hH)
  have hmul : y^2*wienerEval z H≤(1:ℝ)/4*3 :=
    mul_le_mul hy hEval3 hEval0.le (by positivity)
  have hy0 : y ≠ 0 := mul_ne_zero (by rw [hf]; exact neg_ne_zero.mpr ha0.ne') hx0
  change (1-y^2*wienerEval z H)∈Ioo (0:ℝ) 1
  exact ⟨by linarith only [hmul],by linarith only [mul_pos (sq_pos_of_ne_zero hy0) hEval0]⟩

/-- A moving spatial argument can be tested whenever its limit stays
in the nonzero part of the old comparison interval. -/
def OldMovingLimit (Fs : ℕ → ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-1:ℝ) 1, x ≠ 0 → ∀ xs : ℕ → ℝ, Tendsto xs atTop (𝓝 x) →
    (∀ᶠ n in atTop, xs n ∈ Icc (-1:ℝ) 1) →
    Tendsto (fun n => Fs n (xs n)) atTop (𝓝 (G x))

theorem oldMovingLimit_of_uniform {Fs : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hC : ∀ x ∈ Icc (-1:ℝ) 1, ContinuousAt G x)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Icc (-1:ℝ) 1, |Fs n y - G y| ≤ ε) :
    OldMovingLimit Fs G := by
  intro x hx _ xs hxs hIn
  have hd : Tendsto (fun n => Fs n (xs n) - G (xs n)) atTop (𝓝 (0:ℝ)) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [h (ε/2) (half_pos hε), hIn] with n hn hn'
    rw [Real.dist_eq,sub_zero]
    exact (hn _ hn').trans_lt (half_lt_self hε)
  have ht := hd.add ((hC x hx).tendsto.comp hxs)
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using ht

/-- The strict windows make fixed finite suffixes stable even without
a priori window bounds on the approximating maps. -/
theorem OldMovingLimit.normalizedRealReturn {Fs : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (h : OldMovingLimit Fs G) (hW : StrictOldReturnWindow G) :
    OldMovingLimit (fun n => normalizedRealReturn (Fs n)) (normalizedRealReturn G) := by
  intro x hx hx0 xs hxs _
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hDen := h 1 h1 one_ne_zero (fun _ => 1) tendsto_const_nhds (Filter.Eventually.of_forall (fun _ => h1))
  obtain ⟨hu,hv⟩ := hW.2 x hx hx0
  have hU : Tendsto (fun n => Fs n 1 * xs n) atTop (𝓝 (G 1*x)) := hDen.mul hxs
  have hUI : ∀ᶠ n in atTop, Fs n 1 * xs n ∈ Icc (-1:ℝ) 1 :=
    (hU.eventually (Ioo_mem_nhds hu.1 hu.2)).mono (fun _ hn => Ioo_subset_Icc_self hn)
  have hV := h (G 1*x) (Ioo_subset_Icc_self hu) (mul_ne_zero hW.1 hx0) _ hU hUI
  have hVI : ∀ᶠ n in atTop, Fs n (Fs n 1 * xs n) ∈ Icc (-1:ℝ) 1 :=
    (hV.eventually (Ioo_mem_nhds hv.1 hv.2)).mono (fun _ hn => ⟨by linarith [hn.1],hn.2.le⟩)
  have hY := h _ ⟨by linarith [hv.1], hv.2.le⟩ hv.1.ne' _ hV hVI
  exact hY.div hDen hW.1

theorem OldMovingLimit.congr_right {Fs : ℕ → ℝ → ℝ} {G G' : ℝ → ℝ}
    (h : OldMovingLimit Fs G) (he : EqOn G G' (Icc (-1:ℝ) 1)) :
    OldMovingLimit Fs G' := by
  intro x hx hx0 xs hxs hIn
  rw [←he hx]
  exact h x hx hx0 xs hxs hIn

theorem lanford_strict_real_window_of_ball {p : WienerCoeffs}
    (hp : p ∈ Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    StrictOldReturnWindow (lanfordRealCoeffMap p) := by
  have hD := lanfordUnweight_domain_of_weighted_dist hp
  apply lanford_forward_strict_real_window (by linarith only [hD.scale_interval.1])
    (hD.scale_interval.2.trans (by norm_num))
  rw [wiener_norm_tail_eq,abs_of_nonneg (by linarith only [hD.constant_lower])]
  linarith only [hD.constant_upper,hD.tail_bound]

namespace LanfordGrid.Depth32

/-- The nested arguments at all twenty-four stored midpoint input balls satisfy the strict windows. -/
theorem midpoint_strict_real_window {k : ℕ} (hk : k<24) {p : WienerCoeffs}
    (hp : ‖p-Path.middle.center k‖≤(Path.middle.radius k:ℝ)/(unit:ℝ)) :
    StrictOldReturnWindow (lanfordRealCoeffMap p) := by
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
  exact lanford_forward_strict_real_window (by linarith only [hLo,hdiff.1]) (by linarith only [hHi,hdiff.2])
    (by norm_num at hN ⊢; exact hN)

end LanfordGrid.Depth32
#print axioms lanford_forward_strict_real_window
#print axioms oldMovingLimit_of_uniform
#print axioms OldMovingLimit.normalizedRealReturn
#print axioms OldMovingLimit.congr_right
#print axioms lanford_strict_real_window_of_ball
#print axioms LanfordGrid.Depth32.midpoint_strict_real_window

end
end FeigenbaumTangency
