import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstScale

namespace AutonomousStrange.BaseProjective

open Set Function
open scoped Topology
noncomputable section

def criticalWeight (q : UnitAddCircle × ℝ) : ℝ :=
  |Real.cos (Real.pi*(BaseSine.sine q.1+q.2))|

theorem criticalWeight_continuous : Continuous criticalWeight := by
  obtain ⟨L,hL⟩ := circleTest_lipschitz true
  have hf : Continuous BaseSine.sine := hL.continuous
  exact (Real.continuous_cos.comp (continuous_const.mul ((hf.comp continuous_fst).add continuous_snd))).abs

theorem criticalWeight_zero_iff (θ : UnitAddCircle) (τ : ℝ) :
    criticalWeight (θ,τ)=0 ↔ θ∈BaseSine.resonant (τ:UnitAddCircle) := by
  unfold criticalWeight
  rw [abs_eq_zero,Real.cos_eq_zero_iff]
  change (∃ k : ℤ, Real.pi*(BaseSine.sine θ+τ)= (2*(k:ℝ)+1)*Real.pi/2) ↔
    ((BaseSine.sine θ:ℝ):UnitAddCircle)+(τ:UnitAddCircle)=((1/2:ℝ):UnitAddCircle)
  rw [← AddCircle.coe_add,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_one]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have he : Real.pi*(BaseSine.sine θ+τ) = Real.pi*((k:ℝ)+1/2) := by rw [hk]; ring
    have he' := mul_left_cancel₀ Real.pi_ne_zero he
    linarith
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have he : BaseSine.sine θ+τ=(k:ℝ)+1/2 := by linarith
    rw [he]
    ring

theorem firstCritical_isOpen (b τ : ℝ) : IsOpen (firstCritical b τ) := by
  change IsOpen {θ : UnitAddCircle | criticalWeight (θ,τ) < 3/b}
  have h : Continuous (fun θ : UnitAddCircle => (θ,τ)) := continuous_id.prodMk continuous_const
  exact isOpen_lt (criticalWeight_continuous.comp h) continuous_const

private theorem lower_of_positive_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x∈K, 0<f x) :
    ∃ d>0, ∀ x∈K, d≤f x := by
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hf.continuousOn
    exact ⟨f x,hpos x hx,fun y hy => hmin hy⟩
  · exact ⟨1,by norm_num,fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- The actual initial critical set shrinks uniformly into every open
neighborhood of the resonance locus on a compact set of twist values. -/
theorem firstCritical_uniform_shrink {K : Set ℝ} (hK : IsCompact K)
    {U : Set (UnitAddCircle × ℝ)} (hU : IsOpen U)
    (hres : ∀ τ∈K, ∀ θ∈BaseSine.resonant (τ:UnitAddCircle), (θ,τ)∈U) :
    ∃ B : ℝ, 4≤B ∧ ∀ b≥B, ∀ τ∈K, ∀ θ∈firstCritical b τ, (θ,τ)∈U := by
  let L : Set (UnitAddCircle × ℝ) := (univ ×ˢ K) \ U
  have hL : IsCompact L := (isCompact_univ.prod hK).diff hU
  have hp : ∀ q∈L, 0<criticalWeight q := by
    intro q hq
    apply lt_of_le_of_ne (abs_nonneg _)
    intro he
    exact hq.2 (hres q.2 hq.1.2 q.1 ((criticalWeight_zero_iff q.1 q.2).mp he.symm))
  obtain ⟨d,hd,hmin⟩ := lower_of_positive_on_compact hL criticalWeight_continuous hp
  refine ⟨max 4 (4/d),le_max_left _ _,?_⟩
  intro b hb τ hτ θ hθ
  by_contra h
  have hB : 4/d≤b := (le_max_right _ _).trans hb
  have hb₀ : 0<b := by linarith only [(le_max_left (4:ℝ) (4/d)).trans hb]
  have hm : 4≤b*d := (div_le_iff₀ hd).mp hB
  have hlt : 3/b<d := (div_lt_iff₀ hb₀).mpr (by linarith only [hm,mul_comm b d])
  exact (not_lt_of_ge (hmin (θ,τ) ⟨⟨mem_univ _,hτ⟩,h⟩)) (hθ.trans hlt)

private theorem slope_continuous : Continuous BaseSine.slope := by
  obtain ⟨L,hL⟩ := circleTest_lipschitz false
  exact hL.continuous.const_mul (2*Real.pi)

/-- Jäger's first-level lower slope estimate on a compact twist
window that avoids the two explicit exceptional values. -/
theorem firstCritical_uniform_slope {K : Set ℝ} (hK : IsCompact K)
    (hgood : ∀ τ∈K, (τ:UnitAddCircle)∉BaseSine.exceptional) :
    ∃ s B : ℝ, 0<s ∧ 4≤B ∧
      ∀ b≥B, ∀ τ∈K, ∀ θ∈firstCritical b τ, s < |BaseSine.slope θ| := by
  let L : Set (UnitAddCircle × ℝ) := (univ ×ˢ K) ∩ {q | criticalWeight q=0}
  have hL : IsCompact L := (isCompact_univ.prod hK).inter_right
    (isClosed_eq criticalWeight_continuous continuous_const)
  have hs : Continuous (fun q : UnitAddCircle × ℝ => |BaseSine.slope q.1|) :=
    (slope_continuous.comp continuous_fst).abs
  have hp : ∀ q∈L, 0 < |BaseSine.slope q.1| := by
    intro q hq
    exact abs_pos.mpr ((BaseSine.good_twist_transverse (hgood q.2 hq.1.2)).1 q.1
      ((criticalWeight_zero_iff q.1 q.2).mp hq.2))
  obtain ⟨d,hd,hmin⟩ := lower_of_positive_on_compact hL hs hp
  let U : Set (UnitAddCircle × ℝ) := {q | d/2 < |BaseSine.slope q.1|}
  have hU : IsOpen U := isOpen_lt continuous_const hs
  have hres (τ : ℝ) (hτ : τ∈K) (θ : UnitAddCircle) (hθ : θ∈BaseSine.resonant (τ:UnitAddCircle)) :
      (θ,τ)∈U := by
    have h := hmin (θ,τ) ⟨⟨mem_univ _,hτ⟩,(criticalWeight_zero_iff θ τ).mpr hθ⟩
    exact (by linarith : d/2<d).trans_le h
  obtain ⟨B,hB,hshrink⟩ := firstCritical_uniform_shrink hK hU hres
  exact ⟨d/2,B,by positivity,hB,hshrink⟩

/-- An exact real angular lift of the change of the fiber when the
base coordinate is varied. It works at every fiber line. -/
theorem firstScale_phase_derivative (p : Parameter) (x : UnitAddCircle) (u : ℝ) :
    ∃ L : ℝ → ℝ, (∀ v : ℝ, (baseReturn p ((v:UnitAddCircle),x)).2 =
      (baseReturn p ((u:UnitAddCircle),x)).2 + (L v:UnitAddCircle)) ∧
      HasDerivAt L (BaseSine.slope (u:UnitAddCircle)) u ∧
      |BaseSine.slope (u:UnitAddCircle)|<2*Real.pi+1 := by
  refine ⟨fun v => BaseSine.sine (v:UnitAddCircle)-BaseSine.sine (u:UnitAddCircle), ?_,
    (BaseSine.slope_is_derivative u).sub_const _,?_⟩
  · intro v
    change stretch p.2.1 x + BaseSine.forcing (v:UnitAddCircle)+(p.2.2:UnitAddCircle) =
      _ + ((BaseSine.sine (v:UnitAddCircle)-BaseSine.sine (u:UnitAddCircle):ℝ):UnitAddCircle)
    change _ = (stretch p.2.1 x + BaseSine.forcing (u:UnitAddCircle)+(p.2.2:UnitAddCircle)) + _
    rw [AddCircle.coe_sub]
    unfold BaseSine.forcing
    abel
  · have h := circleTest_bounded false (u:UnitAddCircle)
    change |BaseSine.cosine (u:UnitAddCircle)|≤1 at h
    rw [BaseSine.slope,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0≤2*Real.pi)
    linarith

theorem firstScale_twist_derivative (α : ℝ) (a : Pos) (θ x : UnitAddCircle) (τ : ℝ) :
    (∀ v : ℝ, (baseReturn (α,a,v) (θ,x)).2 =
      (baseReturn (α,a,τ) (θ,x)).2+((v-τ:ℝ):UnitAddCircle)) ∧
      HasDerivAt (fun v : ℝ => v-τ) 1 τ := by
  refine ⟨?_,(hasDerivAt_id τ).sub_const τ⟩
  intro v
  change stretch a x+BaseSine.forcing θ+(v:UnitAddCircle) =
    (stretch a x+BaseSine.forcing θ+(τ:UnitAddCircle))+((v-τ:ℝ):UnitAddCircle)
  rw [AddCircle.coe_sub]
  abel

/-- Explicit initial trapping and the strict derivative thresholds of
Jäger's basic scheme, taking its exponent parameter to be five. -/
theorem firstScale_trapping_interior_of_weight (b : ℝ) (hb : 0<b) (h₄ : 4≤b)
    (α τ : ℝ) (θ x : UnitAddCircle) (hθ : θ∉firstCritical b τ) (hx : (b⁻¹)^6 ≤ verticalWeight x) :
    (baseReturn (α,scaleAnisotropy b hb,τ) (θ,x)).2∈interior (firstContracting b) := by
  have ht := firstScale_trapping_of_weight b hb h₄ α τ θ x hθ hx
  have hU : IsOpen {y : UnitAddCircle | (b⁻¹)^2 < verticalWeight y} :=
    isOpen_lt continuous_const verticalWeight_continuous
  have hsub : {y : UnitAddCircle | (b⁻¹)^2 < verticalWeight y} ⊆ firstContracting b := by
    intro y hy
    change (b⁻¹)^2 ≤ verticalWeight y
    exact le_of_lt (show (b⁻¹)^2 < verticalWeight y from hy)
  exact interior_maximal hsub hU ht

theorem firstScale_trapping_interior (b : ℝ) (hb : 0<b) (h₄ : 4≤b)
    (α τ : ℝ) (θ x : UnitAddCircle) (hθ : θ∉firstCritical b τ) (hx : x∉firstExpanding b) :
    (baseReturn (α,scaleAnisotropy b hb,τ) (θ,x)).2∈interior (firstContracting b) :=
  firstScale_trapping_interior_of_weight b hb h₄ α τ θ x hθ (le_of_lt (lt_of_not_ge hx))

#print axioms firstScale_trapping_interior_of_weight

theorem firstScale_Jager_fiber_bounds (b : ℝ) (hb : 0<b) (h₄ : 4≤b)
    (α τ : ℝ) (θ : UnitAddCircle) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (angularLift (α,scaleAnisotropy b hb,τ) θ 1 x) d x ∧
      b^(-5:ℝ)<d ∧ d<b^(5:ℝ) ∧
      ((x:UnitAddCircle)∈firstExpanding b → b^(2/5:ℝ)<d) ∧
      ((x:UnitAddCircle)∈firstContracting b → d<b^(-2/5:ℝ)) := by
  obtain ⟨d,hd,hlo,hhi,hE,hC⟩ := firstScale_fiber_derivative b hb h₄ α τ θ x
  have h₁ : 1<b := by linarith
  have he : b^(2/5:ℝ)<b := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt h₁ (by norm_num : (2/5:ℝ)<1)
  have hc : b⁻¹<b^(-2/5:ℝ) := by
    simpa only [Real.rpow_neg_one] using Real.rpow_lt_rpow_of_exponent_lt h₁ (by norm_num : (-1:ℝ)< -2/5)
  refine ⟨d,hd,?_,?_,fun h => he.trans (hE h),fun h => (hC h).trans hc⟩
  · rw [Real.rpow_neg hb.le,show (5:ℝ)=(5:ℕ) by rfl,Real.rpow_natCast,← inv_pow]
    exact hlo
  · rw [show (5:ℝ)=(5:ℕ) by rfl,Real.rpow_natCast]
    exact hhi

#print axioms firstCritical_uniform_shrink
#print axioms firstCritical_uniform_slope
#print axioms firstScale_phase_derivative
#print axioms firstScale_twist_derivative
#print axioms firstScale_trapping_interior
#print axioms firstScale_Jager_fiber_bounds

end
end AutonomousStrange.BaseProjective
