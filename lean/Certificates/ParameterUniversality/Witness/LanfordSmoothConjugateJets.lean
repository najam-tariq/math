import Witness.LanfordConjugateReturns
import Witness.SquareReadOperator

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Smooth extension of the real divided difference at zero. -/
def smoothZeroSlope (j : ℝ→ℝ) : ℝ→ℝ := scaledAverage 0 (deriv j)

theorem smoothZeroSlope_smooth {j : ℝ→ℝ} (h : ContDiff ℝ shapeSmoothOrder j) :
    ContDiff ℝ shapeSmoothOrder (smoothZeroSlope j) :=
  scaledAverage_smooth 0 (contDiff_infty_iff_deriv.mp h).2

@[simp] theorem smoothZeroSlope_zero (j : ℝ→ℝ) : smoothZeroSlope j 0=deriv j 0 := by
  simp [smoothZeroSlope,scaledAverage]

theorem smoothZeroSlope_mul_arg {j : ℝ→ℝ} (hj : ContDiff ℝ shapeSmoothOrder j)
    (h0 : j 0=0) (r : ℝ) : smoothZeroSlope j r*r=j r := by
  by_cases hr : r=0
  · simp [hr,h0]
  · have h₁ : ContDiff ℝ 1 j := hj.of_le (by simp [shapeSmoothOrder])
    unfold smoothZeroSlope scaledAverage
    simp only [pow_zero,one_mul]
    rw [intervalIntegral.integral_comp_mul_right _ hr,zero_mul,one_mul,
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc h₁.contDiffOn,h0,sub_zero,smul_eq_mul]
    field_simp

theorem smoothZeroSlope_ne_zero_of_injective {j : ℝ→ℝ}
    (hj : ContDiff ℝ shapeSmoothOrder j) (h0 : j 0=0) (hInj : Function.Injective j)
    (hd : deriv j 0≠0) (r : ℝ) : smoothZeroSlope j r≠0 := by
  by_cases hr : r=0
  · simpa [hr] using hd
  · intro h
    have hh := smoothZeroSlope_mul_arg hj h0 r
    rw [h,zero_mul] at hh
    exact hr (hInj (hh.symm.trans h0.symm))

/-- The rescaling formula with its identity extension
at zero, smooth in the scale and in the real argument. -/
def smoothRealRescaling (j : ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  z.2*smoothZeroSlope j (z.1*z.2)/smoothZeroSlope j z.1

theorem smoothRealRescaling_smooth {j : ℝ→ℝ} (hj : ContDiff ℝ shapeSmoothOrder j)
    (h0 : j 0=0) (hInj : Function.Injective j) (hd : deriv j 0≠0) :
    ContDiff ℝ shapeSmoothOrder (smoothRealRescaling j) := by
  have hs := smoothZeroSlope_smooth hj
  exact (contDiff_snd.mul (hs.comp (contDiff_fst.mul contDiff_snd))).div
     (hs.comp contDiff_fst) (fun z => smoothZeroSlope_ne_zero_of_injective hj h0 hInj hd z.1)

@[simp] theorem smoothRealRescaling_at_zero {j : ℝ→ℝ} (hd : deriv j 0≠0) (x : ℝ) :
    smoothRealRescaling j (0,x)=x := by
  simp only [smoothRealRescaling,zero_mul,smoothZeroSlope_zero]
  field_simp

theorem smoothRealRescaling_eq {j : ℝ→ℝ} (hj : ContDiff ℝ shapeSmoothOrder j)
    (h0 : j 0=0) {r : ℝ} (hr : r≠0) (hs : smoothZeroSlope j r≠0) (x : ℝ) :
    smoothRealRescaling j (r,x)=j (r*x)/j r := by
  have h₁ := smoothZeroSlope_mul_arg hj h0 r
  have h₂ := smoothZeroSlope_mul_arg hj h0 (r*x)
  change x*smoothZeroSlope j (r*x)/smoothZeroSlope j r=j (r*x)/j r
  rw [←h₁,←h₂]
  field_simp

private def realVerticalCLM : ℝ →L[ℝ] ℝ×ℝ :=
  (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

private theorem smooth_slice_jet_eq {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (j : ℕ) (z : ℝ×ℝ) :
    iteratedDeriv j (fun x => H (z.1,x)) z.2 =
      iteratedFDeriv ℝ j H z (fun _ => (0,1)) := by
  let G := fun v : ℝ×ℝ => H ((z.1,0)+v)
  have hG : ContDiff ℝ shapeSmoothOrder G := hH.comp (contDiff_const.add contDiff_id)
  have hLine : (fun x => H (z.1,x))=G ∘ realVerticalCLM := by
    funext x
    change H (z.1,x)=H ((z.1,0)+(0,x))
    simp
  rw [hLine,iteratedDeriv_eq_iteratedFDeriv,
    realVerticalCLM.iteratedFDeriv_comp_right hG z.2 (WithTop.coe_le_coe.mpr le_top)]
  change iteratedFDeriv ℝ j G (0,z.2) (fun _ => (0,1))=_
  rw [show iteratedFDeriv ℝ j G (0,z.2)=iteratedFDeriv ℝ j H ((z.1,0)+(0,z.2)) from
    iteratedFDeriv_comp_add_left j (z.1,0) (0,z.2)]
  simp

private theorem smooth_slice_jet_continuous {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (j : ℕ) : Continuous (fun z : ℝ×ℝ => iteratedDeriv j (fun x => H (z.1,x)) z.2) := by
  have he : (fun z : ℝ×ℝ => iteratedDeriv j (fun x => H (z.1,x)) z.2)=
      fun z => iteratedFDeriv ℝ j H z (fun _ => (0,1)) := funext (smooth_slice_jet_eq hH j)
  rw [he]
  have hh : Continuous (fun z => iteratedFDeriv ℝ j H z) :=
    hH.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  fun_prop

/-- Joint smoothness yields uniform convergence of every
finite real jet of the slices on the compact old interval. -/
theorem smooth_slice_finiteJet_tendsto {H : ℝ×ℝ→ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (n : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), FiniteJetBound n (fun x => H (r,x)-H (0,x)) (Icc (-1:ℝ) 1) ε := by
  let I := Icc (-1:ℝ) 1
  let K := I ×ˢ I
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hOrd (j : ℕ) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x∈I,
      |iteratedDeriv j (fun y => H (r,y)-H (0,y)) x|≤ε := by
    let D := fun z : ℝ×ℝ => iteratedDeriv j (fun y => H (z.1,y)) z.2
    have hUc := hK.uniformContinuousOn_of_continuous (smooth_slice_jet_continuous hH j).continuousOn
    obtain ⟨δ,hδ,hUb⟩ := Metric.uniformContinuousOn_iff.mp hUc ε he
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min hδ (by norm_num : (0:ℝ)<1))] with r hr
    intro x hx
    have ha : |r| < min δ 1 := by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hr
    have hK₁ : (r,x)∈K := ⟨abs_le.mp ((lt_min_iff.mp ha).2.le),hx⟩
    have hK₀ : ((0:ℝ),x)∈K := ⟨by norm_num [I],hx⟩
    have hd : dist (r,x) (0,x)<δ := by
      rw [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,max_eq_left (abs_nonneg r)]
      exact (lt_min_iff.mp ha).1
    have hb := hUb (r,x) hK₁ (0,x) hK₀ hd
    rw [Real.dist_eq] at hb
    have hs (a : ℝ) : ContDiff ℝ shapeSmoothOrder (fun y => H (a,y)) :=
      hH.comp (contDiff_const.prodMk contDiff_id)
    have hj : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_fun_sub ((hs r).of_le hj).contDiffAt ((hs 0).of_le hj).contDiffAt]
    exact hb.le
  induction n with
  | zero =>
    filter_upwards [hOrd 0] with r hr
    intro i hi x hx
    rw [Nat.eq_zero_of_le_zero hi]
    exact hr x hx
  | succ n ih =>
    filter_upwards [ih,hOrd (n+1)] with r h₁ h₂
    intro i hi x hx
    by_cases hh : i≤n
    · exact h₁ i hh x hx
    · have h := (show i=n+1 by omega)
      simpa only [h] using h₂ x hx

private theorem normalizedRealReturn_smooth {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn F) :=
  (hF.comp (hF.comp (contDiff_const.mul contDiff_id))).div_const _

private theorem normalizedRealReturn_iterate_smooth {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (n : ℕ) :
    ContDiff ℝ shapeSmoothOrder ((normalizedRealReturn^[n]) F) := by
  induction n with
  | zero => exact hF
  | succ n ih => rw [Function.iterate_succ_apply']; exact normalizedRealReturn_smooth ih

private theorem oldJet_eqOn_of_eqOn {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (he : EqOn f g (Icc (-1:ℝ) 1)) (n : ℕ) :
    EqOn (iteratedDeriv n f) (iteratedDeriv n g) (Icc (-1:ℝ) 1) := by
  have hn : (n:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hClosed : IsClosed {x | iteratedDeriv n f x=iteratedDeriv n g x} :=
    isClosed_eq (hf.continuous_iteratedDeriv n hn) (hg.continuous_iteratedDeriv n hn)
  have hI : Ioo (-1:ℝ) 1 ⊆ {x | iteratedDeriv n f x=iteratedDeriv n g x} := by
    intro x hx
    have hh : f =ᶠ[𝓝 x] g := (he.mono Ioo_subset_Icc_self).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    exact hh.iteratedDeriv_eq n
  have hb := closure_minimal hI hClosed
  rwa [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at hb

private theorem real_conjugate_inverse_deriv_ne_zero (J : ℝ≃ℝ)
    (hJ : ContDiff ℝ shapeSmoothOrder J) (hJi : ContDiff ℝ shapeSmoothOrder J.symm)
    (h0 : J 0=0) : deriv J.symm 0≠0 := by
  have h0i : J.symm 0=0 := J.injective ((J.apply_symm_apply 0).trans h0.symm)
  have he : (J ∘ J.symm : ℝ→ℝ)=id := by funext x; exact J.apply_symm_apply x
  have hh := deriv_comp (0:ℝ) (hJ.differentiable (by simp [shapeSmoothOrder]) (J.symm 0))
    (hJi.differentiable (by simp [shapeSmoothOrder]) 0)
  rw [he,(hasDerivAt_id (0:ℝ)).deriv,h0i] at hh
  exact fun h => by rw [h,mul_zero] at hh; exact one_ne_zero hh

/-- At the checked real branch, the actual normalized
returns of every smooth odd diffeomorphism conjugate
approach the fixed map in every finite old-interval jet. -/
theorem LanfordBranchSetup.normalized_conjugate_returns_finiteJet
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1) 1, F (F (-a*x))= -a*F x)
    (J : ℝ≃ℝ) (hm : StrictMono J) (h0 : J 0=0) (h1 : J 1=1)
    (hOdd : ∀ x : ℝ, J (-x)= -J x)
    (hJ : ContDiff ℝ shapeSmoothOrder J) (hJi : ContDiff ℝ shapeSmoothOrder J.symm)
    (hd : deriv J 0≠0) (m : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, FiniteJetBound m
      (fun x => ((normalizedRealReturn^[n]) (realOddConjugate J F)) x-F x)
      (Icc (-1:ℝ) 1) ε := by
  have h0i : J.symm 0=0 := J.injective ((J.apply_symm_apply 0).trans h0.symm)
  have hdi := real_conjugate_inverse_deriv_ne_zero J hJ hJi h0
  let f := realOddConjugate J F
  have hf : ContDiff ℝ shapeSmoothOrder f := hJ.comp (B.branch.smoothF.comp hJi)
  let G := fun z : ℝ×ℝ => smoothRealRescaling J
    (z.1, F (smoothRealRescaling J.symm (J z.1,z.2)))
  have hG : ContDiff ℝ shapeSmoothOrder G :=
    (smoothRealRescaling_smooth hJ h0 J.injective hd).comp
      (contDiff_fst.prodMk (B.branch.smoothF.comp
        ((smoothRealRescaling_smooth hJi h0i J.symm.injective hdi).comp
          ((hJ.comp contDiff_fst).prodMk contDiff_snd))))
  have hG0 (x : ℝ) : G (0,x)=F x := by
    change smoothRealRescaling J (0,F (smoothRealRescaling J.symm (J 0,x)))=F x
    rw [h0,smoothRealRescaling_at_zero hdi,smoothRealRescaling_at_zero hd]
  have hP : Tendsto (fun n : ℕ => (-a)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_neg,abs_of_pos B.branch.scale_pos]; exact B.branch.scale_lt_one)
  filter_upwards [hP.eventually (smooth_slice_finiteJet_tendsto hG m he)] with n hn
  let r := (-a)^n
  have hr : r≠0 := pow_ne_zero _ (neg_ne_zero.mpr B.branch.scale_pos.ne')
  have hJr : J r≠0 := fun h => hr (J.injective (h.trans h0.symm))
  obtain ⟨K,hK,hKabs,hEq⟩ := B.normalized_conjugate_returns hFixed J hm h0 h1 hOdd n
  have hK' (x : ℝ) : K x=smoothRealRescaling J (r,x) := by
    rw [hK,smoothRealRescaling_eq hJ h0 hr (smoothZeroSlope_ne_zero_of_injective hJ h0 J.injective hd r)]
  have hKi (x : ℝ) : K.symm x=smoothRealRescaling J.symm (J r,x) := by
    rw [smoothRealRescaling_eq hJi h0i hJr
      (smoothZeroSlope_ne_zero_of_injective hJi h0i J.symm.injective hdi (J r)),J.symm_apply_apply]
    have hv : J (r*K.symm x)/J r=x := (hK (K.symm x)).symm.trans (K.apply_symm_apply x)
    have h : J (r*K.symm x)=J r*x := ((div_eq_iff hJr).mp hv).trans (mul_comm _ _)
    have h' := congrArg J.symm h
    rw [J.symm_apply_apply] at h'
    rw [eq_div_iff hr,mul_comm]
    exact h'
  have hLocal : EqOn ((normalizedRealReturn^[n]) f) (fun x => G (r,x)) (Icc (-1:ℝ) 1) := by
    intro x hx
    change ((normalizedRealReturn^[n]) f) x =
      smoothRealRescaling J (r,F (smoothRealRescaling J.symm (J r,x)))
    rw [hEq hx,realOddConjugate,hK',hKi]
  have hs : EqOn (fun x => ((normalizedRealReturn^[n]) f) x-F x)
      (fun x => G (r,x)-G (0,x)) (Icc (-1:ℝ) 1) := by
    intro x hx
    change ((normalizedRealReturn^[n]) f) x-F x=G (r,x)-G (0,x)
    rw [hLocal hx,hG0]
  have hGs (t : ℝ) : ContDiff ℝ shapeSmoothOrder (fun x => G (t,x)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  intro i hi x hx
  change |iteratedDeriv i (fun x => ((normalizedRealReturn^[n]) f) x-F x) x|≤ε
  rw [oldJet_eqOn_of_eqOn ((normalizedRealReturn_iterate_smooth hf n).sub B.branch.smoothF)
    ((hGs r).sub (hGs 0)) hs i hx]
  exact hn i hi x hx

#print axioms LanfordBranchSetup.normalized_conjugate_returns_finiteJet

#print axioms smoothRealRescaling_smooth
#print axioms smooth_slice_finiteJet_tendsto

end
end FeigenbaumTangency
