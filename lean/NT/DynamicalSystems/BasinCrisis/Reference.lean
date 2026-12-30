import Mathlib

namespace BasinCrisis

open Set Function Real
open scoped Topology

abbrev Circle := AddCircle (1:ℝ)
abbrev State := Circle × Circle × ℝ

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

noncomputable def sin1 : Circle→ℝ := AddCircle.liftIco 1 0 (fun x => sin (2*π*x))
noncomputable def sin2 : Circle→ℝ := AddCircle.liftIco 1 0 (fun x => sin (4*π*x))
noncomputable def cos1 : Circle→ℝ := AddCircle.liftIco 1 0 (fun x => cos (2*π*x))

theorem sin1_continuous : Continuous sin1 := by
  apply AddCircle.liftIco_zero_continuous
  · simp [Real.sin_two_pi]
  · fun_prop

theorem sin2_continuous : Continuous sin2 := by
  apply AddCircle.liftIco_zero_continuous
  · simp only [mul_zero,sin_zero,mul_one]
    rw [show 4*π=2*π+2*π by ring,sin_add_two_pi,sin_two_pi]
  · fun_prop

theorem cos1_continuous : Continuous cos1 := by
  apply AddCircle.liftIco_zero_continuous
  · simp [Real.cos_two_pi]
  · fun_prop

theorem sin1_coe {x : ℝ} (hx : x∈Ico 0 1) :
    sin1 (x:Circle)=sin (2*π*x) := AddCircle.liftIco_zero_coe_apply hx

theorem sin2_coe {x : ℝ} (hx : x∈Ico 0 1) :
    sin2 (x:Circle)=sin (4*π*x) := AddCircle.liftIco_zero_coe_apply hx

theorem cos1_coe {x : ℝ} (hx : x∈Ico 0 1) :
    cos1 (x:Circle)=cos (2*π*x) := AddCircle.liftIco_zero_coe_apply hx

private theorem circle_int_zero (j : ℤ) : (((j:ℤ):ℝ):Circle)=0 :=
  (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩

private theorem coe_fract (x : ℝ) : ((Int.fract x:ℝ):Circle)=(x:Circle) := by
  rw [Int.fract,AddCircle.coe_sub,circle_int_zero,sub_zero]

theorem sin1_coe_all (x : ℝ) :
    sin1 (x:Circle)=sin (2*Real.pi*x) := by
  rw [←coe_fract x,sin1_coe ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩]
  have h : 2*Real.pi*(Int.fract x)=2*Real.pi*x+((-(⌊x⌋:ℤ):ℤ):ℝ)*(2*Real.pi) := by
    unfold Int.fract
    push_cast
    ring
  rw [h,sin_add_int_mul_two_pi]

theorem sin2_coe_all (x : ℝ) :
    sin2 (x:Circle)=sin (4*Real.pi*x) := by
  rw [←coe_fract x,sin2_coe ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩]
  have h : 4*Real.pi*(Int.fract x)=4*Real.pi*x+((-(2*⌊x⌋:ℤ):ℤ):ℝ)*(2*Real.pi) := by
    unfold Int.fract
    push_cast
    ring
  rw [h,sin_add_int_mul_two_pi]

theorem cos1_coe_all (x : ℝ) :
    cos1 (x:Circle)=cos (2*Real.pi*x) := by
  rw [←coe_fract x,cos1_coe ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩]
  have h : 2*Real.pi*(Int.fract x)=2*Real.pi*x+((-(⌊x⌋:ℤ):ℤ):ℝ)*(2*Real.pi) := by
    unfold Int.fract
    push_cast
    ring
  rw [h,cos_add_int_mul_two_pi]

@[simp] theorem sin1_zero : sin1 0=0 := by
  have h := sin1_coe (x:=0) (by simp)
  simpa using h
@[simp] theorem sin2_zero : sin2 0=0 := by
  have h := sin2_coe (x:=0) (by simp)
  simpa using h
@[simp] theorem cos1_zero : cos1 0=1 := by
  have h := cos1_coe (x:=0) (by simp)
  simpa using h

noncomputable def forcing (η : ℝ) (x : Circle) : ℝ := η*(1-cos1 x)

theorem forcing_continuous (η : ℝ) : Continuous (forcing η) :=
  continuous_const.mul (continuous_const.sub cos1_continuous)

theorem forcing_bounds {η : ℝ} (hη : 0≤η) (x : Circle) :
    0≤forcing η x ∧ forcing η x≤2*η := by
  obtain ⟨t,ht,hx⟩ := AddCircle.eq_coe_Ico x
  rw [← hx,forcing,cos1_coe ht]
  refine ⟨mul_nonneg hη (sub_nonneg.mpr (cos_le_one _)),?_⟩
  rw [mul_comm 2 η]
  exact mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos (2*π*t)]) hη

@[simp] theorem forcing_zero (η : ℝ) : forcing η 0=0 := by simp [forcing]

theorem forcing_zero_iff {η : ℝ} (hη : 0<η) (x : Circle) :
    forcing η x=0 ↔ x=0 := by
  refine ⟨fun h => ?_,fun h => h ▸ forcing_zero η⟩
  obtain ⟨t,ht,hx⟩ := AddCircle.eq_coe_Ico x
  rw [← hx,forcing,cos1_coe ht] at h
  have hr := (mul_eq_zero.mp h).resolve_left hη.ne'
  have h₁ : -(2*π)<2*π*t := by nlinarith only [Real.pi_pos,ht.1,mul_nonneg Real.pi_pos.le ht.1]
  have h₂ : 2*π*t<2*π :=
    (mul_lt_mul_of_pos_left ht.2 (by positivity : 0<2*π)).trans_eq (mul_one _)
  have he := (cos_eq_one_iff_of_lt_of_lt h₁ h₂).mp (by linarith only [hr])
  have ht0 : t=0 := (mul_eq_zero.mp he).resolve_left (by positivity : 2*π≠0)
  simp [← hx,ht0]

/-- Exact real analytic radial term of the physical-basin reference. -/
noncomputable def radial (z : ℝ) : ℝ := 2*(1-cos z)*sin (z+1)/sin 1

theorem sin_one_pos : 0<sin 1 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])

@[simp] theorem radial_zero : radial 0=0 := by simp [radial]
@[simp] theorem radial_minus_one : radial (-1)=0 := by simp [radial]

theorem radial_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n radial := by
  unfold radial
  fun_prop

theorem radial_cos_positive {z : ℝ} (hz : z ∈ Icc (-2:ℝ) 2) (hn : z≠0) :
    0<1-cos z := by
  apply sub_pos.mpr
  apply lt_of_le_of_ne (cos_le_one _)
  exact fun h => hn ((cos_eq_one_iff_of_lt_of_lt
    (by linarith [hz.1,pi_gt_three]) (by linarith [hz.2,pi_gt_three])).mp h)

theorem radial_pos {z : ℝ} (hz : z ∈ Icc (-2:ℝ) 2) (h₁ : -1<z) (hz₀ : z≠0) :
    0<radial z := by
  unfold radial
  refine div_pos (mul_pos (mul_pos (by norm_num) (radial_cos_positive hz hz₀)) ?_) sin_one_pos
  exact sin_pos_of_pos_of_lt_pi (by linarith only [h₁]) (by linarith [hz.2,pi_gt_three])

theorem radial_neg {z : ℝ} (hz : z ∈ Icc (-2:ℝ) 2) (h₁ : z < -1) : radial z<0 := by
  unfold radial
  apply div_neg_of_neg_of_pos _ sin_one_pos
  exact mul_neg_of_pos_of_neg
    (mul_pos (by norm_num) (radial_cos_positive hz (by linarith only [h₁])))
    (sin_neg_of_neg_of_neg_pi_lt (by linarith only [h₁]) (by linarith [hz.1,pi_gt_three]))

theorem radial_nonneg_upper {z : ℝ} (hz : z ∈ Icc (-(3/4):ℝ) 2) : 0≤radial z := by
  by_cases he : z=0
  · simp [he]
  · exact (radial_pos ⟨by linarith only [hz.1],hz.2⟩ (by linarith only [hz.1]) he).le

theorem radial_derivative_bound : ∃ B : ℝ, 0<B ∧ ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B := by
  have h : Continuous (deriv radial) := (radial_contDiff 1).continuous_deriv (by norm_num)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) h.continuousOn
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z hz => (by simpa [Real.norm_eq_abs] using hB z hz : |deriv radial z|≤B).trans (le_max_right _ _)⟩

noncomputable def angle (δ ν : ℝ) (x θ : Circle) : Circle :=
  θ+((ν+(δ/(2*π))*(sin1 x*sin1 θ+sin2 x*cos1 θ):ℝ):Circle)

noncomputable def realHeight (ε η μ : ℝ) (x : Circle) (z : ℝ) : ℝ :=
  z-ε*radial z+ε*(forcing η x-μ)

/-- Physical-band reference (m=4k+1). The height has not yet been
extended to the auxiliary periodic height coordinate. -/
noncomputable def reference (k : ℕ) (δ ν ε η μ : ℝ) (s : State) : State :=
  ((4*k+1) • s.1,angle δ ν s.1 s.2.1,realHeight ε η μ s.1 s.2.2)

theorem angle_continuous (δ ν : ℝ) : Continuous (fun s : State => angle δ ν s.1 s.2.1) := by
  unfold angle
  refine (continuous_fst.comp continuous_snd).add (AddCircle.continuous_mk' (p:=1) |>.comp ?_)
  exact continuous_const.add (continuous_const.mul
    (((sin1_continuous.comp continuous_fst).mul (sin1_continuous.comp (continuous_fst.comp continuous_snd))).add
      ((sin2_continuous.comp continuous_fst).mul (cos1_continuous.comp (continuous_fst.comp continuous_snd)))))

theorem height_continuous (ε η μ : ℝ) : Continuous (fun s : State => realHeight ε η μ s.1 s.2.2) := by
  unfold realHeight
  have h := continuous_snd.comp (continuous_snd (X:=Circle) (Y:=Circle×ℝ))
  exact (h.sub (continuous_const.mul ((radial_contDiff 0).continuous.comp h))).add
    (continuous_const.mul (((forcing_continuous η).comp continuous_fst).sub continuous_const))

theorem reference_continuous (k : ℕ) (δ ν ε η μ : ℝ) :
    Continuous (reference k δ ν ε η μ) :=
  ((continuous_nsmul (4*k+1)).comp continuous_fst).prodMk ((angle_continuous δ ν).prodMk (height_continuous ε η μ))

theorem height_strict_mono {B ε : ℝ} (hε : 0≤ε) (hB : ε*B<1)
    (hder : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B) (η μ : ℝ) (x : Circle) :
    StrictMonoOn (realHeight ε η μ x) (Icc (-2:ℝ) 2) := by
  have hd (z : ℝ) : HasDerivAt (realHeight ε η μ x) (1-ε*deriv radial z) z := by
    have dh := ((hasDerivAt_id z).sub
      (((radial_contDiff 1).differentiable (by norm_num)).differentiableAt.hasDerivAt.const_mul ε))
    exact dh.add_const _
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact continuousOn_of_forall_continuousAt (fun z _ => (hd z).continuousAt)
  · intro z hz
    rw [(hd z).deriv]
    have hz' := hder z (interior_subset hz)
    have hp := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hz') hε
    linarith only [hB,hp]

theorem angle_on_center (δ ν : ℝ) (θ : Circle) : angle δ ν 0 θ=θ+(ν:Circle) := by
  simp [angle]

noncomputable def contact (θ : Circle) : State := (0,θ,0)

theorem critical_reference_circle (k : ℕ) (δ ν ε η : ℝ) (θ : Circle) :
    reference k δ ν ε η 0 (contact θ)=contact (θ+(ν:Circle)) := by
  simp [reference,contact,angle_on_center,realHeight]

theorem circle_iterate (k : ℕ) (δ ν ε η : ℝ) (θ : Circle) (n : ℕ) :
    ((reference k δ ν ε η 0)^[n]) (contact θ) = contact (θ+n • (ν:Circle)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,critical_reference_circle,succ_nsmul,add_assoc]

theorem irrational_period_exclusion {ν : ℝ} (hν : Irrational ν) {n : ℕ} (hn : 0<n) :
    n • (ν:Circle)≠0 := by
  intro h
  rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff] at h
  obtain ⟨j,hj⟩ := h
  simp only [zsmul_eq_mul,nsmul_eq_mul,mul_one] at hj
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  apply hν
  refine ⟨(j:ℚ)/(n:ℚ),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  exact (div_eq_iff hn').mpr (by rw [mul_comm,← hj])

theorem no_periodic_contact (k : ℕ) (δ : ℝ) {ν : ℝ} (hν : Irrational ν)
    (ε η : ℝ) (θ : Circle) {n : ℕ} (hn : 0<n) :
    ((reference k δ ν ε η 0)^[n]) (contact θ)≠contact θ := by
  rw [circle_iterate]
  intro h
  have hθ := congrArg (fun s : State => s.2.1) h
  change θ+n • (ν:Circle)=θ at hθ
  exact irrational_period_exclusion hν hn (add_left_cancel (hθ.trans (add_zero θ).symm))

#print axioms no_periodic_contact

end BasinCrisis
