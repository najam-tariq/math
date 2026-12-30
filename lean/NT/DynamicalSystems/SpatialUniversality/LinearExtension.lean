import NT.DynamicalSystems.SpatialUniversality.ExactModel

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

structure LinearModel (a : ℝ) (F : ℝ→ℝ) : Prop extends ExactModel a F where
  left : ∀ x≤ -a, F x=2*x+1+a
  right : ∀ x≥1, F x= -a-(x-1)/a
  rising : StrictMonoOn F (Iic 0)
  falling : StrictAntiOn F (Ici 0)

private theorem integral_line {D : ℝ→ℝ} (hc : Continuous D) {m x y : ℝ}
    (hm : ∀ z∈uIcc x y, D z=m) : primitive D y=primitive D x+(y-x)*m := by
  have he : (∫ z in x..y, D z) = ∫ _ in x..y, m :=
    intervalIntegral.integral_congr (fun z hz => hm z hz)
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  unfold primitive
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x y),he,add_assoc]

theorem linear_model_exists {a : ℝ} (ha : ScaleRange a) :
    ∃ F : ℝ→ℝ, LinearModel a F := by
  obtain ⟨G,hG,hd⟩ := exact_model_exists ha
  let D := fun x => deriv G (max (-a) (min 1 x))
  let F := primitive D
  have hp := ha.pos
  have ha1 : a<1 := by linarith only [ha.2]
  have hc : Continuous D := hd.cont.comp (continuous_const.max (continuous_const.min continuous_id))
  have hder (x : ℝ) : HasDerivAt F (D x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have hs : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hder x).differentiableAt,by rw [show deriv F=D from funext fun x => (hder x).deriv]; exact hc⟩
  have hcl (x : ℝ) (hx : x∈core a) : D x=deriv G x := by
    unfold D
    rw [min_eq_right hx.2,max_eq_right hx.1]
  have h0 : (0:ℝ)∈core a := ⟨neg_nonpos.mpr hp.le,zero_le_one⟩
  have he : EqOn F G (core a) := by
    intro x hx
    have hh (y : ℝ) (hy : y∈uIcc 0 x) : HasDerivAt G (D y) y := by
      have hi : y∈core a := (ordConnected_Icc.uIcc_subset h0 hx) hy
      rw [hcl y hi]
      exact (hG.smooth.differentiable one_ne_zero y).hasDerivAt
    unfold F primitive
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh (hc.intervalIntegrable 0 x),
      hG.identities.1,add_sub_cancel]
  have hsub : Icc (0:ℝ) 1⊆core a := Icc_subset_Icc_left (neg_nonpos.mpr hp.le)
  have hl (x : ℝ) (hx : x≤ -a) : F x=2*x+1+a := by
    have hm (z : ℝ) (hz : z∈uIcc (-a) x) : D z=2 := by
      rw [uIcc_of_ge hx] at hz
      unfold D
      rw [max_eq_left ((min_le_right 1 z).trans hz.2),hG.slopes.1.deriv]
    have hf : F (-a)=1-a := by
      rw [he (show -a∈core a from ⟨le_rfl,by linarith⟩),hG.tip _ ⟨le_rfl,by linarith⟩]
      field_simp
    exact (integral_line hc hm).trans (show F (-a)+(x- -a)*2=2*x+1+a by rw [hf]; ring)
  have hr (x : ℝ) (hx : 1≤x) : F x= -a-(x-1)/a := by
    have hm (z : ℝ) (hz : z∈uIcc 1 x) : D z= -1/a := by
      rw [uIcc_of_le hx] at hz
      unfold D
      rw [min_eq_left hz.1,max_eq_right (by linarith : -a≤1),hG.slopes.2.deriv]
    have hf : F 1= -a := (he (hsub (by norm_num : (1:ℝ)∈Icc (0:ℝ) 1))).trans hG.identities.2.1
    exact (integral_line hc hm).trans (show F 1+(x-1)*(-1/a)= -a-(x-1)/a by rw [hf]; ring)
  have htip (x : ℝ) (hx : x∈Icc (-a) a) : F x=1-x^2/a :=
    (he (show x∈core a from ⟨hx.1,hx.2.trans ha1.le⟩)).trans (hG.tip x hx)
  have hfall : StrictAntiOn F (Ici 0) := by
    have hA : StrictAntiOn F (Icc 0 1) := by
      intro x hx y hy hxy
      rw [he (hsub hx),he (hsub hy)]
      exact hG.decreasing hx hy hxy
    have hB : StrictAntiOn F (Ici 1) := by
      intro x hx y hy hxy
      rw [hr x hx,hr y hy]
      exact sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_right hxy 1) hp) _
    rw [←Icc_union_Ici_eq_Ici (zero_le_one : (0:ℝ)≤1)]
    exact hA.union hB (isGreatest_Icc zero_le_one) isLeast_Ici
  have hRise : StrictMonoOn F (Iic 0) := by
    have hA : StrictMonoOn F (Iic (-a)) := by
      intro x hx y hy hxy
      rw [hl x hx,hl y hy]
      linarith only [hxy]
    have hB : StrictMonoOn F (Icc (-a) 0) := by
      intro x hx y hy hxy
      rw [htip x ⟨hx.1,hx.2.trans hp.le⟩,htip y ⟨hy.1,hy.2.trans hp.le⟩]
      have hh : y^2<x^2 := by nlinarith only [hy.2,hxy,mul_neg_of_neg_of_pos (show x+y<0 by linarith only [hy.2,hxy]) (sub_pos.mpr hxy)]
      exact sub_lt_sub_left (div_lt_div_of_pos_right hh hp) _
    rw [←Iic_union_Icc_eq_Iic (neg_nonpos.mpr hp.le)]
    exact hA.union hB isGreatest_Iic (isLeast_Icc (neg_nonpos.mpr hp.le))
  have hCore : ArchivedCore a F := by
    refine ⟨hp,ha.2,htip,?_,?_,hs.continuous.continuousOn,fun x _ => (hder x).differentiableAt⟩
    · intro x hx
      have ht : transition a x∈core a := by
        have h2 : x^2≤1 := by nlinarith only [hx.1,hx.2,mul_le_mul_of_nonneg_left hx.2 hx.1]
        unfold transition core
        exact ⟨by linarith only [hp,mul_le_mul_of_nonneg_left h2 hp.le],sub_le_self _ (by positivity)⟩
      rw [he ht,he (hsub hx),hG.tile x hx]
    · intro x hx
      rw [he hx]
      exact hG.invariant hx
  have hgap : Icc a (1-a)⊆core a := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨F,⟨⟨hCore,ha,hs,fun _ hx => (he (hgap hx)).trans (hG.cubic hx),hfall.mono Icc_subset_Ici_self,
    ?_,?_,?_⟩,hl,hr,hRise,hfall⟩⟩
  · intro x hx
    rw [(hder x).deriv,hcl x (hgap hx)]
    exact hG.gap_bound x hx
  · have hh := hder (-a)
    rwa [hcl _ ⟨le_rfl,by linarith⟩,hG.slopes.1.deriv] at hh
  · have hh := hder 1
    rwa [hcl _ ⟨by linarith,le_rfl⟩,hG.slopes.2.deriv] at hh

#print axioms linear_model_exists

end
end FeigenbaumSpatial
