import Witness.LanfordConjugateReturns

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem real_deriv_bounded_of_zero_far {v : ℝ→ℝ}
    (hv : ContDiff ℝ shapeSmoothOrder v)
    (hfar : ∀ x, (4:ℝ)≤ |x| → v x=0) :
    ∃ A≥1, ∀ x, |deriv v x|≤A := by
  obtain ⟨A,hA,hB⟩ := exists_finite_jet_bound hv 1 (isCompact_Icc (a:=(-5:ℝ)) (b:=5))
  refine ⟨A,hA,fun x => ?_⟩
  by_cases hx : |x|≤5
  · have hI := abs_le.mp hx
    simpa only [iteratedDeriv_one] using hB 1 le_rfl x hI
  · have hOpen : (4:ℝ)< |x| := lt_trans (by norm_num) (lt_of_not_ge hx)
    have hEv : v =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hOpen] with y hy
      exact hfar y hy.le
    rw [hEv.deriv_eq,deriv_const,abs_zero]
    linarith

private theorem exists_smooth_odd_cutoff {v : ℝ→ℝ} (hv : ContDiff ℝ shapeSmoothOrder v)
    (ho : IsOddField v) :
    ∃ w : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder w ∧ IsOddField w ∧
      (∀ x∈Icc (-2:ℝ) 2, w =ᶠ[𝓝 x] v) ∧ ∀ x, (4:ℝ)≤ |x| → w x=0 := by
  obtain ⟨ρ,hρ,_,hρU,_,hρK⟩ := exists_interval_plateau
    (K:=Icc (-1:ℝ) 9) (lo:=(-2:ℝ)) (hi:=16)
    isCompact_Icc ⟨0,by constructor <;> norm_num⟩ (by
      intro x hx
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
  let w := fun x => ρ (x^2)*v x
  have hsq : ContDiff ℝ shapeSmoothOrder (fun x : ℝ => x^2) := contDiff_id.pow 2
  refine ⟨w,(hρ.comp hsq).mul hv,?_,?_,?_⟩
  · intro x
    change ρ ((-x)^2)*v (-x)=-(ρ (x^2)*v x)
    rw [neg_sq,ho x,mul_neg]
  · intro x hx
    have hx2 : x^2≤4 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx : |x|≤2) 2
      norm_num [sq_abs] at h
      exact h
    have hIn : x^2∈Ioo (-1:ℝ) 9 := ⟨by linarith only [sq_nonneg x],by linarith only [hx2]⟩
    filter_upwards [hsq.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hIn)] with y hy
    have he : ρ (y^2)=1 := hρK (Ioo_subset_Icc_self hy)
    change ρ (y^2)*v y=v y
    rw [he,one_mul]
  · intro x hx
    have hx2 : (16:ℝ)≤x^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hx 2
      norm_num [sq_abs] at h
      exact h
    have he : x^2∉tsupport ρ := fun h => (not_lt_of_ge hx2) (hρU h).2
    change ρ (x^2)*v x=0
    rw [image_eq_zero_of_notMem_tsupport he,zero_mul]

private theorem eventually_odd_quadratic_global_increasing {w : ℝ→ℝ}
    (hw : ContDiff ℝ shapeSmoothOrder w) (hfar : ∀ x, (4:ℝ)≤ |x| → w x=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), StrictMono (oddQuadraticCoordinate w t) ∧
      Function.Surjective (oddQuadraticCoordinate w t) ∧
      ∀ x, 0<deriv (oddQuadraticCoordinate w t) x := by
  let c := fun x => (1/2)*(deriv w x*w x)
  have hd : ContDiff ℝ shapeSmoothOrder (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  have hc : ContDiff ℝ shapeSmoothOrder c := contDiff_const.mul (hd.mul hw)
  have hcFar (x : ℝ) (hx : (4:ℝ)≤ |x|) : c x=0 := by simp [c,hfar x hx]
  obtain ⟨A,hA,hAB⟩ := real_deriv_bounded_of_zero_far hw hfar
  obtain ⟨B,hB,hBB⟩ := real_deriv_bounded_of_zero_far hc hcFar
  let D := fun t : ℝ => |t| * A+|t|^2*B
  have hD : Continuous D := (continuous_abs.mul continuous_const).add
    ((continuous_abs.pow 2).mul continuous_const)
  have hSmall : D 0<(1:ℝ)/2 := by norm_num [D]
  filter_upwards [(isOpen_lt hD continuous_const).mem_nhds hSmall] with t ht
  let C := oddQuadraticCoordinate w t
  have hC : ContDiff ℝ shapeSmoothOrder C :=
    (contDiff_id.add (contDiff_const.mul hw)).add (contDiff_const.mul hc)
  have hp (x : ℝ) : 0<deriv C x := by
    have h := ((hasDerivAt_id x).add
      ((hw.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt.const_mul t)).add
      ((hc.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt.const_mul (t*t))
    have he : HasDerivAt C (1+t*deriv w x+(t*t)*deriv c x) x := h
    rw [he.deriv]
    have h₁ := (abs_le.mp (show |t*deriv w x|≤ |t| * A from by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hAB x) (abs_nonneg _))).1
    have h₂ := (abs_le.mp (show |(t*t)*deriv c x|≤ |t|^2*B from by
      rw [abs_mul,abs_mul,pow_two]; exact mul_le_mul_of_nonneg_left (hBB x) (by positivity))).1
    change |t| * A+|t|^2*B<(1:ℝ)/2 at ht
    linarith only [h₁,h₂,ht]
  refine ⟨strictMono_of_deriv_pos hp,?_,hp⟩
  intro y
  let l := min (-5:ℝ) (y-1)
  let r := max (5:ℝ) (y+1)
  have hl : l≤ -5 := min_le_left _ _
  have hr : 5≤r := le_max_left _ _
  have hlY : l≤y := (min_le_right _ _).trans (by linarith)
  have hrY : y≤r := (by linarith : y≤y+1).trans (le_max_right _ _)
  have hLF : (4:ℝ)≤ |l| := by rw [abs_of_nonpos (by linarith only [hl])]; linarith only [hl]
  have hRF : (4:ℝ)≤ |r| := by rw [abs_of_nonneg (by linarith only [hr])]; linarith only [hr]
  have hfix (x : ℝ) (hx : (4:ℝ)≤ |x|) : C x=x := by
    simp [C,oddQuadraticCoordinate,hfar x hx]
  have hmem : y∈Icc (C l) (C r) := by rw [hfix l hLF,hfix r hRF]; exact ⟨hlY,hrY⟩
  obtain ⟨x,_,he⟩ := intermediate_value_Icc (hlY.trans hrY) hC.continuous.continuousOn hmem
  exact ⟨x,he⟩

private theorem smooth_inverse_of_everywhere_deriv_ne_zero (J : ℝ≃ℝ)
    (hJ : ContDiff ℝ shapeSmoothOrder J) (hd : ∀ x, deriv J x≠0) :
    ContDiff ℝ shapeSmoothOrder J.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let x := J.symm y
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv J x) (hd x))
  have hJ' : HasFDerivAt J (L : ℝ →L[ℝ] ℝ) x :=
    (hJ.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt.hasFDerivAt
  have hJs : ContDiffAt ℝ shapeSmoothOrder J x := hJ.contDiffAt
  have hn : shapeSmoothOrder≠0 := by simp [shapeSmoothOrder]
  let E := hJs.toOpenPartialHomeomorph J hJ' hn
  have hxy : J x=y := J.apply_symm_apply y
  have hy : y∈E.target := hxy ▸ hJs.image_mem_toOpenPartialHomeomorph_target hJ' hn
  have hLoc : ContDiffAt ℝ shapeSmoothOrder E.symm y := by
    rw [←hxy]
    exact hJs.to_localInverse hJ' hn
  apply hLoc.congr_of_eventuallyEq
  filter_upwards [E.open_target.mem_nhds hy] with z hz
  have hh : J (E.symm z)=z := E.right_inv hz
  exact J.injective ((J.apply_symm_apply z).trans hh.symm)

/-- Represent the actual inverse chosen on the old collar
by a smooth global odd conjugacy at sufficiently small time.
The cutoff changes only the coordinate outside that collar. -/
theorem eventually_normalizedQuadraticConjugacy_global
    {F v : ℝ→ℝ} (hv : ContDiff ℝ shapeSmoothOrder v) (hOdd : IsOddField v)
    (hF : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ J : ℝ≃ℝ,
      StrictMono J ∧ J 0=0 ∧ J 1=1 ∧ (∀ x : ℝ, J (-x)= -J x) ∧
      ContDiff ℝ shapeSmoothOrder J ∧ ContDiff ℝ shapeSmoothOrder J.symm ∧
      deriv J 0≠0 ∧ EqOn (normalizedQuadraticConjugacy F v t) (realOddConjugate J F) (Icc (-1:ℝ) 1) := by
  obtain ⟨w,hw,ho,hNear,hfar⟩ := exists_smooth_odd_cutoff hv hOdd
  filter_upwards [eventually_odd_quadratic_global_increasing hw hfar] with t ht
  obtain ⟨hM,hOnto,hD⟩ := ht
  let C := oddQuadraticCoordinate w t
  let c := C 1
  have hCo := oddQuadraticCoordinate_odd ho t
  have hC0 : C 0=0 := by
    have h := hCo 0
    rw [neg_zero] at h
    change C 0= -C 0 at h
    linarith
  have hc : 0<c := hC0 ▸ hM (by norm_num : (0:ℝ)<1)
  have hC : ContDiff ℝ shapeSmoothOrder C := by
    have hW := (contDiff_infty_iff_deriv.mp hw).2
    exact (contDiff_id.add (contDiff_const.mul hw)).add
      (contDiff_const.mul (contDiff_const.mul (hW.mul hw)))
  let f := fun x => C x/c
  have hJm : StrictMono f := by
    intro x y hxy
    exact (div_lt_div_iff_of_pos_right hc).mpr (hM hxy)
  have hJs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hOnto (y*c)
    refine ⟨x,?_⟩
    change C x/c=y
    change C x=y*c at hx
    rw [hx,mul_div_cancel_right₀ y hc.ne']
  let J := Equiv.ofBijective f ⟨hJm.injective,hJs⟩
  have hJm' : StrictMono J := hJm
  have hJe (x : ℝ) : J x=C x/c := rfl
  have hJ0 : J 0=0 := by rw [hJe,hC0,zero_div]
  have hJ1 : J 1=1 := div_self hc.ne'
  have hJo (x : ℝ) : J (-x)= -J x := by
    rw [hJe,hJe,show C (-x)= -C x from hCo x,neg_div]
  have hJ : ContDiff ℝ shapeSmoothOrder J := hC.div_const _
  have hJd (x : ℝ) : deriv J x≠0 := by
    change deriv (fun y => C y/c) x≠0
    rw [deriv_div_const]
    exact div_ne_zero (hD x).ne' hc.ne'
  have hJi := smooth_inverse_of_everywhere_deriv_ne_zero J hJ hJd
  have hK (x : ℝ) (hx : x∈Icc (-2:ℝ) 2) : C x=oddQuadraticCoordinate v t x := by
    unfold C oddQuadraticCoordinate
    rw [(hNear x hx).eq_of_nhds,(hNear x hx).deriv_eq]
  have hInj : InjOn (oddQuadraticCoordinate v t) (Icc (-2:ℝ) 2) := by
    intro x hx y hy he
    apply hM.injective
    change C x=C y
    rwa [hK x hx,hK y hy]
  have hOld : Icc (-1:ℝ) 1 ⊆ Icc (-2:ℝ) 2 :=
    fun _ hx => ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have h1I : (1:ℝ)∈Icc (-1) 1 := by norm_num
  have h1C : c=oddQuadraticCoordinate v t 1 := hK 1 (hOld h1I)
  refine ⟨J,hJm',hJ0,hJ1,hJo,hJ,hJi,hJd 0,?_⟩
  intro x hx
  let y := J.symm x
  have hyx : J y=x := J.apply_symm_apply x
  have hJm1 : J (-1)= -1 := (hJo 1).trans (congrArg Neg.neg hJ1)
  have hy : y∈Icc (-1:ℝ) 1 := by
    constructor
    · apply (hJm'.le_iff_le).mp
      rw [hJm1,hyx]
      exact hx.1
    · apply (hJm'.le_iff_le).mp
      rw [hJ1,hyx]
      exact hx.2
  have hCy : C y=c*x := by
    rw [hJe] at hyx
    exact ((div_eq_iff hc.ne').mp hyx).trans (mul_comm _ _)
  have hInverse : oddQuadraticInverse v t (oddQuadraticCoordinate v t 1*x)=y := by
    rw [←h1C,←hCy,hK y (hOld hy)]
    exact hInj.leftInvOn_invFunOn (hOld hy)
  rw [normalizedQuadraticConjugacy,hInverse,←h1C,realOddConjugate,hJe,hK (F y) (hOld (hF hy))]

#print axioms eventually_normalizedQuadraticConjugacy_global

end
end FeigenbaumTangency
