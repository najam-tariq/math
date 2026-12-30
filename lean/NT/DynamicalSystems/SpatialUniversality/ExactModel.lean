import NT.DynamicalSystems.SpatialUniversality.TileRigidity

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

/-- The graph in the archive, including the cubic bridge, with no
unspecified freedom left on the invariant interval. -/
structure ExactModel (a : ℝ) (F : ℝ→ℝ)  : Prop extends ArchivedCore a F where
  scale : ScaleRange a
  smooth : ContDiff ℝ 1 F
  cubic : EqOn F (bridge a) (Icc a (1-a))
  decreasing : StrictAntiOn F (Icc 0 1)
  gap_bound : ∀ x∈Icc a (1-a), deriv F x≤ -41/40
  slopes : HasDerivAt F 2 (-a) ∧ HasDerivAt F (-1/a) 1

theorem exact_model_exists {a : ℝ} (ha : ScaleRange a) : ∃ F, ExactModel a F ∧ TileSlope a (deriv F) := by
  obtain ⟨D,h⟩ := exists_tile_slope ha
  have hp := ha.pos
  refine ⟨primitive D,⟨h.archived ha,ha,h.smooth,fun _ hx => h.on_bridge ha hx,h.decreasing ha,
    ?_,?_,?_⟩,?_⟩
  · intro x hx
    rw [(h.hasDeriv x).deriv,h.gap x hx]
    exact bridge_decrease ha x hx
  · have hd := h.hasDeriv (-a)
    rwa [h.tip _ (by linarith : -a≤a),show -2*(-a)/a=2 by field_simp] at hd
  · rw [←h.endSlope]
    exact h.hasDeriv _
  · rw [show deriv (primitive D)=D from funext fun x => (h.hasDeriv x).deriv]
    exact h

/-- The tile equation and the two prescribed pieces determine all
values on the core, including at the accumulation point. -/
theorem ExactModel.unique {a : ℝ} {F G : ℝ→ℝ}
    (hF : ExactModel a F) (hG : ExactModel a G) : EqOn F G (core a) := by
  have ha := hF.a_pos
  have hb := hF.a_upper
  have hbase (x : ℝ) (hx : x∈core a) (hle : x≤1-a) : F x=G x := by
    rcases le_total x a with h|h
    · rw [hF.tip _ ⟨hx.1,h⟩,hG.tip _ ⟨hx.1,h⟩]
    · exact (hF.cubic ⟨h,hle⟩).trans (hG.cubic ⟨h,hle⟩).symm
  let d := fun x => |F x-G x|
  obtain ⟨x,hx,hmax⟩ := (isCompact_Icc : IsCompact (core a)).exists_isMaxOn
    ⟨0,neg_nonpos.mpr ha.le,zero_le_one⟩ (hF.smooth.continuous.sub hG.smooth.continuous).abs.continuousOn
  have hz : d x=0 := by
    rcases le_total x (1-a) with h|h
    · simp [d,hbase x hx h]
    have hc : Continuous (transition a) := by unfold transition; fun_prop
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show x∈Icc (transition a 1) (transition a 0) by simpa [transition] using And.intro h hx.2)
    have hyx : d y≤d x := hmax ⟨(neg_nonpos.mpr ha.le).trans hy.1,hy.2⟩
    have heq : d x=a*d y := by
      unfold d
      rw [←he,hF.tile _ hy,hG.tile _ hy,←mul_sub,abs_mul,abs_neg,abs_of_pos ha]
    have hn : 0≤d y := abs_nonneg _
    nlinarith only [hyx,heq,mul_le_mul_of_nonneg_right hb hn,hn]
  intro y hy
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((show d y≤d x from hmax hy).trans_eq hz))

theorem ExactModel.identities {a : ℝ} {F : ℝ→ℝ} (h : ExactModel a F) :
    F 0=1 ∧ F 1= -a ∧ ∀ n : ℕ,
      (F^[2^n]) 0=(-a)^n ∧
      (F^[2^(n+1)]) 0/(F^[2^n]) 0= -a ∧
      ∀ x∈core a, (F^[2^n]) (((-a)^n)*x)/(-a)^n=F x := by
  have hp := h.a_pos
  have hc : (0:ℝ)∈core a := ⟨neg_nonpos.mpr hp.le,zero_le_one⟩
  have h0 : F 0=1 := by rw [h.tip _ ⟨hc.1,hp.le⟩]; simp
  have h1 := h.tile 0 (by norm_num)
  rw [show transition a 0=1 by simp [transition],h0,mul_one] at h1
  have hpow (n : ℕ) (x : ℝ) (hx : x∈core a) :=
    scaled_returns hp h.a_upper h.invariant
      (fun _ hy => first_return_identity hp h.a_upper h.tip h.tile hy) n hx
  have hcrit (n : ℕ) : (F^[2^n]) 0=(-a)^n := by
    simpa only [mul_zero,h0,mul_one] using hpow n 0 hc
  refine ⟨h0,h1,fun n => ⟨hcrit n,?_,?_⟩⟩
  · rw [hcrit,hcrit,pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero _ (neg_ne_zero.mpr hp.ne'))]
  · intro x hx
    rw [hpow n x hx,mul_div_cancel_left₀ _ (pow_ne_zero _ (neg_ne_zero.mpr hp.ne'))]

/-- No hypotheses on an unknown map: both archived examples exist,
are uniquely prescribed on their cores and exhibit the obstruction. -/
theorem exact_models_obstructed {a : ℝ} (ha : ScaleRange a) :
    ∃ F : ℝ→ℝ, ExactModel a F ∧ (∀ G, ExactModel a G → EqOn F G (core a)) ∧
      (∀ n : ℕ, (F^[2^(n+1)]) 0/(F^[2^n]) 0= -a ∧
        ∀ x∈core a, (F^[2^n]) (((-a)^n)*x)/(-a)^n=F x) ∧
      ∃ q∈Ioo (0:ℝ) 1, transition a q=q ∧ CoreObstruction a q F ∧
        ∀ x∈Ioc (0:ℝ) 1, x≠q → deriv F x<0 := by
  obtain ⟨F,hF,hd⟩ := exact_model_exists ha
  obtain ⟨q,hq,hfix,hobs⟩ := archived_quadratic_core_obstruction hF.toArchivedCore
  refine ⟨F,hF,fun _ h => hF.unique h,fun n => (hF.identities.2.2 n).2,q,hq,hfix,hobs,?_⟩
  exact fun _ hx he => hd.negative ha (Ioo_subset_Icc_self hq) hfix hx he

#print axioms exact_model_exists
#print axioms ExactModel.unique
#print axioms ExactModel.identities
#print axioms exact_models_obstructed

end
end FeigenbaumSpatial
