import NT.DynamicalSystems.BasinCrisis.ReferenceTrap

namespace BasinCrisis

open Set Function Real
open scoped Topology

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

noncomputable def quarter : Circle := ((1/4:ℝ):Circle)

theorem quarter_fixed (k : ℕ) : (4*k+1) • quarter=quarter := by
  unfold quarter
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  have he : ((4*k+1:ℕ):ℝ)*(1/4)=(k:ℝ)+1/4 := by push_cast; ring
  have hzero : ((k:ℝ):Circle)=0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨(k:ℤ),by simp [zsmul_eq_mul]⟩
  rw [he,AddCircle.coe_add,hzero,zero_add]

@[simp] theorem sin1_quarter : sin1 quarter=1 := by
  rw [quarter,sin1_coe (by norm_num),show 2*π*(1/4)=π/2 by ring,sin_pi_div_two]

@[simp] theorem sin2_quarter : sin2 quarter=0 := by
  rw [quarter,sin2_coe (by norm_num),show 4*π*(1/4)=π by ring,sin_pi]

@[simp] theorem cos1_quarter : cos1 quarter=0 := by
  rw [quarter,cos1_coe (by norm_num),show 2*π*(1/4)=π/2 by ring,cos_pi_div_two]

theorem quarter_angle_fixed {δ ν : ℝ} (hδ : 0<δ) (hν : 0<ν) (hνu : ν<δ/(2*π)) :
    ∃ θ : Circle, angle δ ν quarter θ=θ := by
  let a := -(2*π*ν/δ)
  have hpi : 0<2*π := by positivity
  have ha1 : -1≤a := by
    have a₁ := (lt_div_iff₀ hpi).mp hνu
    have a₂ : 2*π*ν/δ<1 := (div_lt_one hδ).mpr (by rwa [mul_comm] at a₁)
    dsimp [a]
    linarith only [a₂]
  have ha2 : a≤1 := by
    have hq := div_nonneg (mul_nonneg hpi.le hν.le) hδ.le
    dsimp [a]
    linarith only [hq]
  let t := (π-arcsin a)/(2*π)
  have ht : t∈Ico 0 1 := by
    unfold t
    exact ⟨div_nonneg (by linarith [arcsin_le_pi_div_two a,pi_pos]) hpi.le,
      (div_lt_one hpi).mpr (by linarith [neg_pi_div_two_le_arcsin a,pi_pos])⟩
  have hs : sin (2*π*t)=a := by
    unfold t
    rw [mul_div_cancel₀ _ hpi.ne',sin_pi_sub,sin_arcsin ha1 ha2]
  refine ⟨(t:Circle),?_⟩
  simp only [angle,sin1_quarter,sin2_quarter,one_mul,zero_mul,add_zero,sin1_coe ht,hs]
  have he : ν+δ/(2*π)*a=0 := by unfold a; field_simp [hδ.ne',pi_pos.ne']; ring
  rw [he,AddCircle.coe_zero,add_zero]

namespace GoodParameters

variable {ε η ρ : ℝ} (P : GoodParameters ε η ρ)
include P

/-- A fixed point of the full reference attractor away from the
aperiodic circle. It is an actual simultaneous solution of the
three coordinate fixed-point equations. -/
theorem reference_fixed_in_upper {δ ν μ : ℝ} (hδ : 0<δ) (hν : 0<ν)
    (hνu : ν<δ/(2*π)) (hμ : |μ|≤ρ) (hn : μ≤0) (k : ℕ) :
    ∃ s : State, s∈openSlab 0 highTop ∧ reference k δ ν ε η μ s=s := by
  obtain ⟨θ,hθ⟩ := quarter_angle_fixed hδ hν hνu
  let f := fun z => realHeight ε η μ quarter z-z
  have hF : Continuous f := by
    unfold f realHeight
    exact ((continuous_id.sub (continuous_const.mul (radial_contDiff 0).continuous)).add
      continuous_const).sub continuous_id
  have h₀ : 0<f 0 := by
    simp only [f,realHeight,radial_zero,mul_zero,sub_zero,zero_add,forcing,cos1_quarter,
      mul_one]
    exact mul_pos P.positive_step (sub_pos.mpr (hn.trans_lt P.positive_forcing))
  have h₁ : f highTop<0 := sub_neg.mpr
    (P.upper_endpoint_inward_of_bound (abs_le.mp hμ).1 P.high_inward quarter)
  have hh := intermediate_value_Icc' (by norm_num : (0:ℝ)≤highTop) hF.continuousOn
  obtain ⟨z,hz,he⟩ := hh (show (0:ℝ)∈Icc (f highTop) (f 0) from ⟨h₁.le,h₀.le⟩)
  have hz₀ : 0<z := by
    by_contra! h
    have hz' : z=0 := le_antisymm h hz.1
    rw [hz'] at he
    exact h₀.ne' he
  have hz₁ : z<highTop := by
    by_contra! h
    have hz' : z=highTop := le_antisymm hz.2 h
    rw [hz'] at he
    exact h₁.ne he
  refine ⟨(quarter,θ,z),⟨hz₀,hz₁⟩,?_⟩
  exact Prod.ext (quarter_fixed k) (Prod.ext hθ (sub_eq_zero.mp he))

/-- A global irrational-rotation factor on the critical upper core
would send its fixed point to a fixed point of that rotation. -/
theorem critical_no_irrational_factor {δ ν : ℝ} (hδ : 0<δ) (hν : 0<ν)
    (hνu : ν<δ/(2*π)) (k : ℕ) {α : ℝ} (hα : Irrational α) (factor : State→Circle) :
    ¬∀ s∈trapCore (reference k δ ν ε η 0) upperBand,
      factor (reference k δ ν ε η 0 s)=factor s+(α:Circle) := by
  obtain ⟨s,hs,hf⟩ := P.reference_fixed_in_upper hδ hν hνu
    (μ:=0) (by simpa using P.positive_window.le) le_rfl k
  have hF (n : ℕ) : ((reference k δ ν ε η 0)^[n]) s=s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,hf]
  have hcore : s∈trapCore (reference k δ ν ε η 0) upperBand :=
    mem_trapCore.mpr fun n => ⟨s,openSlab_subset _ _ hs,hF n⟩
  intro h
  have he := h s hcore
  rw [hf] at he
  have hzero : (α:Circle)=0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  exact irrational_period_exclusion hα (by norm_num : 0<(1:ℕ)) (by simpa using hzero)

end GoodParameters

#print axioms GoodParameters.critical_no_irrational_factor

end BasinCrisis
