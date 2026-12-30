import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFiberSegments

namespace AutonomousStrange.BaseProjective

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem planeOrbit_real_smul (p : Parameter) (θ : UnitAddCircle) (v : ℂ) (c : ℝ) (n : ℕ) :
    planeOrbit p θ ((c:ℂ)*v) n=(c:ℂ)*planeOrbit p θ v n := by
  simp only [← planeOrbitCLM_apply,← Complex.real_smul]
  exact (planeOrbitCLM p θ n).map_smul c v

theorem growthLimit_real_smul (p : Parameter) (θ : UnitAddCircle) {v : ℂ} (hv : v≠0)
    {c : ℝ} (hc : c≠0) {L : ℝ} (h : growthLimit p θ v L) :
    growthLimit p θ ((c:ℂ)*v) L := by
  have hcR : ‖(c:ℂ)‖≠0 := norm_ne_zero_iff.mpr (by exact_mod_cast hc)
  have hK := tendsto_const_div_atTop_nhds_zero_nat (Real.log ‖(c:ℂ)‖)
  have ht := hK.add h
  rw [zero_add] at ht
  exact ht.congr (fun n => by
    rw [planeOrbit_real_smul,norm_mul,Real.log_mul hcR
      (norm_ne_zero_iff.mpr (planeOrbit_ne p θ hv n)),add_div])

theorem growthLimit_add_of_bounded (p : Parameter) (θ : UnitAddCircle) {u s : ℂ}
    (hu : u≠0) {B L : ℝ} (hB : 0≤B) (hL : 0<L) (hU : growthLimit p θ u L)
    (hS : ∀ᶠ n in atTop, ‖planeOrbit p θ s n‖≤B) :
    growthLimit p θ (u+s) L := by
  let δ := L/2
  have hδ : 0<δ := half_pos hL
  have hδL : δ<L := half_lt_self hL
  have hExp : Tendsto (fun n : ℕ => Real.exp (δ*(n:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop)
  have hLog : ∀ᶠ n : ℕ in atTop,
      |Real.log ‖planeOrbit p θ (u+s) n‖-Real.log ‖planeOrbit p θ u n‖|≤Real.log 2 := by
    filter_upwards [orbit_norm_eventually_lower p θ hu hδL hU,hExp.eventually_ge_atTop (2*B),hS]
      with n hn hb hs
    let U := ‖planeOrbit p θ u n‖
    let V := ‖planeOrbit p θ (u+s) n‖
    have huP : 0<U := norm_pos_iff.mpr (planeOrbit_ne p θ hu n)
    have hUB : 2*B≤U := hb.trans hn
    have hV : V≤U+‖planeOrbit p θ s n‖ := by
      unfold V U
      rw [planeOrbit_add]
      exact norm_add_le _ _
    have hU' : U≤V+‖planeOrbit p θ s n‖ := by
      unfold U V
      rw [planeOrbit_add]
      simpa only [add_sub_cancel_right] using
        norm_sub_le (planeOrbit p θ u n+planeOrbit p θ s n) (planeOrbit p θ s n)
    have hLow : U/2≤V := by linarith only [hU',hUB,hs]
    have hHigh : V≤U*2 := by linarith only [hV,hUB,hs,hB]
    have l := Real.log_le_log (half_pos huP) hLow
    have r := Real.log_le_log ((half_pos huP).trans_le hLow) hHigh
    rw [Real.log_div huP.ne' two_ne_zero] at l
    rw [Real.log_mul huP.ne' two_ne_zero] at r
    exact abs_le.mpr ⟨by linarith only [l],by linarith only [r]⟩
  have hSmall : Tendsto (fun n : ℕ => (Real.log ‖planeOrbit p θ (u+s) n‖ -
      Real.log ‖planeOrbit p θ u n‖)/(n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
    filter_upwards [hLog] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
    exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
  have ht := hU.add hSmall
  rw [add_zero] at ht
  exact ht.congr (fun n => by ring)

theorem wedge_zero_same_line {v w : ℂ} (hv : v≠0) (hw : w≠0) (h : wedge v w=0) :
    circleLine v hv=circleLine w hw := by
  have he := lineUnit_chord v w hv hw
  rw [h,abs_zero,mul_zero,zero_div] at he
  have hLine : lineUnit v hv=lineUnit w hw :=
    Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp he))
  apply phaseCircle.injective
  simpa only [phaseCircle_line] using hLine

theorem growthLimit_of_split_away_from_stable (p : Parameter) (θ : UnitAddCircle)
    {u s v : ℂ} (hu : u≠0) (hs : s≠0) (hv : v≠0) (hBasis : wedge u s≠0)
    (hAway : circleLine v hv≠circleLine s hs)
    {Lu Ls : ℝ} (hLu : 0<Lu) (hLs : Ls<0)
    (huG : growthLimit p θ u Lu) (hsG : growthLimit p θ s Ls) :
    growthLimit p θ v Lu := by
  let c := wedge v s/wedge u s
  let d := wedge u v/wedge u s
  have hV : v=(c:ℂ)*u+(d:ℂ)*s := by
    apply Complex.ext
    · simp only [c,d,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero]
      field_simp [hBasis]
      unfold wedge
      ring
    · simp only [c,d,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero]
      field_simp [hBasis]
      unfold wedge
      ring
  have hc : c≠0 := div_ne_zero (fun h => hAway (wedge_zero_same_line hv hs h)) hBasis
  have hcC : (c:ℂ)≠0 := by exact_mod_cast hc
  have hBound : ∀ᶠ n in atTop, ‖planeOrbit p θ ((d:ℂ)*s) n‖≤‖(d:ℂ)‖ := by
    filter_upwards [orbit_norm_eventually_small p θ hs hLs hsG] with n hn
    rw [planeOrbit_real_smul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg (d:ℂ)) hn
  rw [hV]
  exact growthLimit_add_of_bounded p θ (mul_ne_zero hcC hu) (norm_nonneg _) hLu
    (growthLimit_real_smul p θ hu hc huG) hBound

/-- For a supplied expanding/contracting split, the fiber exponent is
minus twice the expanding rate at every angle other than the stable line. -/
theorem fiber_exponent_away_from_stable (p : Parameter) (θ : UnitAddCircle) (x : ℝ)
    {u s : ℂ} (hu : u≠0) (hs : s≠0) (hBasis : wedge u s≠0)
    (hAway : (x:UnitAddCircle)≠circleLine s hs)
    {Lu Ls : ℝ} (hLu : 0<Lu) (hLs : Ls<0)
    (huG : growthLimit p θ u Lu) (hsG : growthLimit p θ s Ls) :
    Tendsto (fun n : ℕ => Real.log (fiberJacobian p θ n x)/(n:ℝ)) atTop (𝓝 (-2*Lu)) := by
  apply fiber_log_jacobian_tendsto
  apply growthLimit_of_split_away_from_stable p θ hu hs (unitVector_ne x) hBasis
    _ hLu hLs huG hsG
  simpa only [circleLine_unitVector] using hAway

theorem volume_ae_avoids_line (φ : UnitAddCircle) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ), (x:UnitAddCircle)≠φ := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hCount : {x : ℝ | (x:UnitAddCircle)=(y:UnitAddCircle)}.Countable := by
    refine (countable_range (fun k : ℤ => y+(k:ℝ))).mono ?_
    intro x hx
    have hz : ((x-y:ℝ):UnitAddCircle)=0 := by rw [AddCircle.coe_sub,hx,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hz
    refine ⟨k,?_⟩
    simp only [zsmul_eq_mul,mul_one] at hk
    linarith only [hk]
  apply ae_iff.mpr
  simpa only [not_not] using hCount.measure_zero (volume : Measure ℝ)

theorem fiber_exponent_ae_of_split (p : Parameter) (θ : UnitAddCircle)
    {u s : ℂ} (hu : u≠0) (hs : s≠0) (hw : wedge u s≠0)
    {Lu Ls : ℝ} (hLu : 0<Lu) (hLs : Ls<0)
    (huG : growthLimit p θ u Lu) (hsG : growthLimit p θ s Ls) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      Tendsto (fun n : ℕ => Real.log (fiberJacobian p θ n x)/(n:ℝ)) atTop (𝓝 (-2*Lu)) :=
  (volume_ae_avoids_line (circleLine s hs)).mono (fun x hx =>
    fiber_exponent_away_from_stable p θ x hu hs hw hx hLu hLs huG hsG)

theorem continuous_planeStep_phase (p : Parameter) :
    Continuous (fun z : UnitAddCircle × ℂ => planeStep p z.1 z.2) := by
  obtain ⟨K,hK⟩ := circleTest_lipschitz true
  have hSin : Continuous BaseSine.sine := hK.continuous
  have hAngle : Continuous (twistAngle p) := continuous_const.mul (hSin.add continuous_const)
  have hExp : Continuous (fun θ => (Circle.exp (twistAngle p θ):ℂ)) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp hAngle)
  rw [show (fun z : UnitAddCircle × ℂ => planeStep p z.1 z.2) =
    fun z => (Circle.exp (twistAngle p z.1):ℂ)*planeStretchCLM p.2.1 z.2 from by
      funext z; rw [planeStep,planeStretchCLM_apply]]
  exact (hExp.comp continuous_fst).mul ((planeStretchCLM p.2.1).continuous.comp continuous_snd)

theorem continuous_orbitCurve_phase (p : Parameter) (n : ℕ) :
    Continuous (fun z : UnitAddCircle × ℝ => orbitCurve p z.1 n z.2) := by
  induction n with
  | zero =>
    exact (continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul continuous_id))).comp continuous_snd
  | succ n ih =>
    have hφ : Continuous (fun z : UnitAddCircle × ℝ => phaseOrbit p z.1 n) :=
      continuous_fst.add continuous_const
    have hc : Continuous ((fun w : UnitAddCircle × ℂ => planeStep p w.1 w.2) ∘
        fun z : UnitAddCircle × ℝ => (phaseOrbit p z.1 n,orbitCurve p z.1 n z.2)) :=
      (continuous_planeStep_phase p).comp (hφ.prodMk ih)
    simpa only [Function.comp_def,orbitCurve,planeOrbit] using hc

/-- Fubini gives the fiber exponent for almost every phase and real angle
from a supplied almost-everywhere split with common expanding rate. -/
theorem fiber_exponent_ae_prod (p : Parameter) {L : ℝ} (hL : 0 < L)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ u s Ls, u≠0 ∧ s≠0 ∧
      wedge u s≠0 ∧ Ls<0 ∧ growthLimit p θ u L ∧ growthLimit p θ s Ls) :
    ∀ᵐ z ∂(volume : Measure UnitAddCircle).prod (volume : Measure ℝ),
      Tendsto (fun n : ℕ => Real.log (fiberJacobian p z.1 n z.2)/(n:ℝ)) atTop (𝓝 (-2*L)) := by
  have hm (n : ℕ) :
      Measurable (fun z : UnitAddCircle × ℝ => Real.log (fiberJacobian p z.1 n z.2)/(n:ℝ)) :=
    ((((continuous_orbitCurve_phase p n).norm.measurable.pow_const 2).inv).log).div_const _
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun hm measurable_const)).mpr
  filter_upwards [hSplit] with θ hθ
  obtain ⟨u,s,Ls,hu,hs,hw,hLs,huG,hsG⟩ := hθ
  exact fiber_exponent_ae_of_split p θ hu hs hw hL hLs huG hsG

#print axioms growthLimit_real_smul
#print axioms growthLimit_add_of_bounded
#print axioms growthLimit_of_split_away_from_stable
#print axioms fiber_exponent_away_from_stable
#print axioms fiber_exponent_ae_prod

end
end AutonomousStrange.BaseProjective
