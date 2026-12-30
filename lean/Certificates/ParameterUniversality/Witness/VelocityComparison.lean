import Witness.TwoScaleSlope
import Witness.ReturnCurvatureCaps
import Witness.FlipChordVariation

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

theorem CurvatureCap.scale {f : ℝ→ℝ} {I : Set ℝ} {C L r : ℝ}
    (h : CurvatureCap f I C) (hr : |r|≤L) :
    CurvatureCap (fun x => r*f x) I (L*C) := by
  intro x hx
  obtain ⟨hd,hd',hb⟩ := h x hx
  rw [deriv_const_mul_field',deriv_const_mul_field,abs_mul]
  exact ⟨hd.const_mul _,hd'.const_mul _,mul_le_mul hr hb (abs_nonneg _) (by linarith [abs_nonneg r])⟩

theorem coefficient_direction_cap {v : WienerCoeffs} {M : ℝ} (hm : ‖v‖≤M) :
    CurvatureCap (lanfordRealCoeffDirection v) (Ioo (-1:ℝ) 1) (8*M) := by
  intro x hx
  have hx' := abs_lt.mpr hx
  have ha := lanfordRealCoeffMap_analyticAt v hx'.le
  have he : lanfordRealCoeffMap 0 =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx')] with y hy
    rw [lanfordRealCoeffMap_eq_affine 0 (le_of_lt hy),map_zero,add_zero]
  have h := (chord_jet_bounds v 0 hx' hx'.le le_rfl (by rwa [sub_zero] : ‖v-0‖≤M)).2.2
  rw [he.deriv.deriv_eq,deriv_const',deriv_const,sub_zero] at h
  unfold lanfordRealCoeffDirection
  rw [deriv_sub_const_fun]
  exact ⟨ha.differentiableAt.sub_const _,ha.deriv.differentiableAt,
    h.trans (mul_le_mul_of_nonneg_right (by norm_num) ((norm_nonneg _).trans hm))⟩

/-- A common spatial curvature bound for the parameter velocities
lets the finite-increment comparison pass to mixed derivatives. -/
theorem velocity_comparison {ι : Type*} {l : Filter ι}
    {U : ι→ℝ→ℝ} {v : ι→WienerCoeffs} {u : ι→ℝ} {C M x : ℝ}
    (hx : |x|<1) (hu : Tendsto u l (𝓝 x)) (hC : 0≤C) (hM : 0≤M)
    (hF : ∀ᶠ i in l, CurvatureCap (U i) (Ioo (-1:ℝ) 1) C ∧
      ∀ z∈Ioo (-1:ℝ) 1, |deriv (U i) z|≤C)
    (hv : ∀ᶠ i in l, ‖v i‖≤M)
    (hV : ∀ᶠ z in 𝓝 x, Tendsto (fun i => U i z-lanfordRealCoeffDirection (v i) z) l (𝓝 0)) :
    Tendsto (fun i => U i (u i)-lanfordRealCoeffDirection (v i) x) l (𝓝 0) ∧
    Tendsto (fun i => deriv (U i) (u i)-deriv (lanfordRealCoeffDirection (v i)) x) l (𝓝 0) := by
  let I := Ioo (-1:ℝ) 1
  have hxI : x∈I := abs_lt.mp hx
  have hI := isOpen_Ioo.mem_nhds hxI
  refine ⟨?_,transfer_derivative_difference (convex_Ioo _ _) hI hu hC (by positivity : 0≤8*M)
    (hF.mono fun _ h => h.1) (hv.mono fun _ h => coefficient_direction_cap h) hV⟩
  have hsmall : Tendsto (fun i => C*‖u i-x‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using (hu.sub_const x).norm.const_mul C
  have hdiff : Tendsto (fun i => U i (u i)-U i x) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    filter_upwards [hF,hu.eventually_mem hI] with i hi hui
    exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hi.1 z hz).1)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hi.2 z hz) (convex_Ioo _ _) hxI hui
  simpa only [sub_add_sub_cancel,zero_add] using hdiff.add hV.self_of_nhds

def twoScale (s : ℝ) : Filter (ℝ×ℕ) := (𝓝[>] s).curry atTop

theorem twoScale_second (s : ℝ) : Tendsto Prod.snd (twoScale s) atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem twoScale_first (s : ℝ) : Tendsto Prod.fst (twoScale s) (𝓝[>] s) :=
  tendsto_fst.mono_left curry_le_prod

theorem lift_velocity_comparison {A : ℝ→ℝ} {Q : ℝ→WienerCoeffs} {U : ℕ→ℝ→ℝ→ℝ}
    {T u : ℕ→ℝ} {s x M L B : ℝ} {I : Set ℝ}
    (hM : 0≤M) (hL : 0<L) (hB : 0≤B) (hI : Convex ℝ I) (hx : |x|<1)
    (hu : Tendsto u atTop (𝓝 x)) (hA : ContinuousAt A s)
    (hs : ∀ᶠ t in 𝓝[>] s, A t∈I ∧ A s<A t ∧ slope A s t≤L)
    (hv : ∀ᶠ t in 𝓝[>] s, ‖slope Q s t‖≤B)
    (hT : Tendsto T atTop (𝓝 (A s))) (hTmem : ∀ᶠ j in atTop, T j∈I)
    (hD : ∀ᶠ j in atTop, ∀ t∈I, LiftBudget (U j) M t)
    (h0 : ∀ᶠ y in 𝓝 x, Tendsto (fun j => U j (T j) y) atTop (𝓝 (lanfordRealCoeffMap (Q s) y)))
    (h1 : ∀ᶠ y in 𝓝 x, ∀ᶠ t in 𝓝[>] s,
      Tendsto (fun j => U j (A t) y) atTop (𝓝 (lanfordRealCoeffMap (Q t) y))) :
    let V := fun j => timeVelocity (U j) (T j)
    let W := fun t => lanfordRealCoeffDirection (slope Q s t)
    Tendsto (fun w : ℝ×ℕ => slope A s w.1*V w.2 (u w.2)-W w.1 x) (twoScale s) (𝓝 0) ∧
      Tendsto (fun w : ℝ×ℕ => slope A s w.1*deriv (V w.2) (u w.2)-deriv (W w.1) x)
        (twoScale s) (𝓝 0) := by
  intro V W
  let F := fun (w : ℝ×ℕ) (y : ℝ) => slope A s w.1*V w.2 y
  let v := fun w : ℝ×ℕ => slope Q s w.1
  have hF : ∀ᶠ w in twoScale s, CurvatureCap (F w) (Ioo (-1:ℝ) 1) (L*M) ∧
      ∀ z∈Ioo (-1:ℝ) 1, |deriv (F w) z|≤L*M := by
    filter_upwards [(twoScale_first s).eventually hs,(twoScale_second s).eventually hTmem,
      (twoScale_second s).eventually hD,(twoScale_first s).eventually self_mem_nhdsWithin]
      with w hw hj hd hgt
    have h := (hd _ hj).space
    have hle : |slope A s w.1|≤L := by
      rw [abs_of_pos ((slope_pos_iff_of_le (le_of_lt hgt)).mpr hw.2.1)]
      exact hw.2.2
    refine ⟨h.2.1.scale hle,?_⟩
    intro z hz
    unfold F
    rw [deriv_const_mul_field,abs_mul]
    exact mul_le_mul hle (h.2.2 z hz) (abs_nonneg _) hL.le
  have hV : ∀ᶠ y in 𝓝 x, Tendsto (fun w => F w y-lanfordRealCoeffDirection (v w) y)
      (twoScale s) (𝓝 0) := by
    filter_upwards [h0,h1,continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds hx)]
      with y hy0 hy1 hy
    have he := two_scale_slope (F:=fun j t => U j t y) (f:=fun t => lanfordRealCoeffMap (Q t) y)
      hL hI hA hs hT hTmem (hD.mono fun j hj => time_cap_of_lifts hj (abs_le.mp (le_of_lt hy))) hy0 hy1
    apply he.congr'
    filter_upwards [(twoScale_first s).eventually self_mem_nhdsWithin] with w hw
    rw [slope_def_field (fun t => lanfordRealCoeffMap (Q t) y),(direction_diff Q s w.1 hy).1,mul_div_cancel_left₀ _ (sub_pos.mpr hw).ne']
    rfl
  have hh := velocity_comparison (U:=F) (v:=v) hx (hu.comp (twoScale_second s)) (mul_nonneg hL.le hM)
    hB hF ((twoScale_first s).eventually hv) hV
  refine ⟨hh.1,?_⟩
  simpa only [F,deriv_const_mul_field',comp_apply] using hh.2

#print axioms coefficient_direction_cap
#print axioms velocity_comparison
#print axioms lift_velocity_comparison
end
end FeigenbaumTangency.LanfordFlipBox
