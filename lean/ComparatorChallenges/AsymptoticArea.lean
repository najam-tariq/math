/- Frozen reference for family 006. Keep separate from the candidate import graph. -/
import NT.Geometry.AsymptoticArea.Truncation

open Real Set Filter GromovVisual
open scoped Topology

namespace GromovArea
noncomputable section

def picked {a b₁ b₂ : ℝ} (R : ℝ) : Set Vec := by
  classical
  exact if h : Nonempty (Cuts a b₁ b₂ R) then competitor (Classical.choice h) else ∅

theorem plane_atTop (a : ℝ) : Tendsto (planeTotal a) atTop atTop := by
  have hp : 0 < 1+1/cosh (2*a) := by positivity
  have h := tendsto_atTop_add_const_right _ (-2) (cosh_atTop.const_mul_atTop hp)
  simpa only [planeTotal,sub_eq_add_neg] using h.const_mul_atTop (show 0 < 2*π by positivity)

theorem plane_over_normal (a : ℝ) : Tendsto (fun R => planeTotal a R/normal R) atTop
    (𝓝 (1+1/cosh (2*a))) := by
  have ht := cosh_atTop.inv_tendsto_atTop
  let c := 1+1/cosh (2*a)
  have h1 : Tendsto (fun R : ℝ => c-2*(cosh R)⁻¹) atTop (𝓝 c) := by
    simpa using (ht.const_mul (2:ℝ)).const_sub c
  have h2 : Tendsto (fun R : ℝ => 1-(cosh R)⁻¹) atTop (𝓝 1) := by
    simpa using ht.const_sub (1:ℝ)
  apply (by simpa using h1.div h2 one_ne_zero : Tendsto (fun R : ℝ =>
    (c-2*(cosh R)⁻¹)/(1-(cosh R)⁻¹)) atTop (𝓝 c)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hc := cosh_pos R
  have h1' := sub_pos.mpr (one_lt_cosh.mpr hR.ne')
  unfold planeTotal normal planeDiskArea
  dsimp [c]
  have hh : 1-(cosh R)⁻¹ = (cosh R-1)/cosh R := by
    field_simp [hc.ne']
  rw [hh]
  field_simp [hc.ne',h1'.ne',pi_ne_zero]

theorem bounded_over_infinite {f A : ℝ → ℝ} {M : ℝ} (hA : Tendsto A atTop atTop)
    (hf : ∀ᶠ R in atTop, |f R|≤M) : Tendsto (fun R => f R/A R) atTop (𝓝 0) := by
  have hg : Tendsto (fun R => M/A R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hA.inv_tendsto_atTop.const_mul M
  have hc : Tendsto (fun R => |f R/A R|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hg
    filter_upwards [hf,hA.eventually_gt_atTop 0] with R hR hpos
    rw [abs_div,abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hR hpos.le
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hc)

theorem ratio_from_bound {f A : ℝ → ℝ} (c : ℝ) {M : ℝ} (hA : Tendsto A atTop atTop)
    (hf : ∀ᶠ R in atTop, |f R-c*A R|≤M) : Tendsto (fun R => f R/A R) atTop (𝓝 c) := by
  have h := bounded_over_infinite hA hf
  have h0 : Tendsto (fun R => c+(f R-c*A R)/A R) atTop (𝓝 c) := by
    simpa using h.const_add c
  apply h0.congr'
  filter_upwards [hA.eventually_gt_atTop 0] with R hR
  field_simp [hR.ne']
  ring

def AsymptoticallyMinimizing (G : Geometry) (S : Set Vec) (w : Vec) : Prop :=
  ∀ ε>0, ∀ᶠ R : ℝ in atTop, ∀ D ⊆ closedBall w R,
    G.spansCut D (S ∩ sphere w R) →
    G.area (S ∩ closedBall w R) < (1+ε)*G.area D

theorem Geometry.asymptotic_comparison {a b₁ b₂ : ℝ} (G : Geometry)
    (ha : 0<a) (hb : 0<b₁) (h₁₂ : b₁<b₂) (ha₁ : opening b₁=a) (ha₂ : opening b₂=a) :
    let D := picked (a := a) (b₁ := b₁) (b₂ := b₂)
    let areaW := fun R => G.area (W a b₁ b₂ ∩ closedBall (center a) R)
    let areaD := fun R => G.area (D R)
    (∀ᶠ R in atTop,
       D R ⊆ closedBall (center a) R ∧ G.spansCut (D R) (W a b₁ b₂ ∩ sphere (center a) R)) ∧
    Tendsto (fun R => areaW R/areaD R) atTop (𝓝 3) ∧
    Tendsto (fun R => R⁻¹*log (areaW R/normal R)) atTop (𝓝 0) ∧
    (∀ᶠ R in atTop, 2*areaD R < areaW R) := by
  dsimp only
  let AW := fun R => G.area (W a b₁ b₂ ∩ closedBall (center a) R)
  let AD := fun R => G.area (picked (a := a) (b₁ := b₁) (b₂ := b₂) R)
  let AP := planeTotal a
  have hb₂ := hb.trans h₁₂
  obtain ⟨A,B,hA,hB,hE⟩ := cut_area_comparison ha hb hb₂
  have hEv : ∀ᶠ R : ℝ in atTop,
      picked (a := a) (b₁ := b₁) (b₂ := b₂) R ⊆ closedBall (center a) R ∧
      G.spansCut (picked (a := a) (b₁ := b₁) (b₂ := b₂) R) (W a b₁ b₂ ∩ sphere (center a) R) ∧
      |AW R-3*AP R|≤A ∧ AP R≤AD R ∧ AD R≤AP R+B*exp (-R) := by
    filter_upwards [hE,cuts_eventually ha hb hb₂ ha₁ ha₂,eventually_gt_atTop (2*a)]
      with R hEst hCut hR
    let C := Classical.choice hCut
    have he := hEst C
    obtain ⟨span,lower,upper⟩ := G.competitor_est ha hb h₁₂ ha₁ ha₂ C hR
    simp only [AW,AD,picked,dif_pos hCut]
    rw [G.dens_sum ha hb h₁₂ ha₁ ha₂ C]
    exact ⟨competitor_inside C,span,he.1,lower,upper.trans (add_le_add (le_refl _) he.2.2)⟩
  have hP := plane_atTop a
  have hW : Tendsto (fun R => AW R/AP R) atTop (𝓝 3) :=
    ratio_from_bound 3 hP (hEv.mono fun _ h => h.2.2.1)
  have hD : Tendsto (fun R => AD R/AP R) atTop (𝓝 1) := by
    apply ratio_from_bound (M := B) 1 hP
    filter_upwards [hEv,eventually_ge_atTop (0:ℝ)] with R h hR
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h.2.2.2.1)]
    have he : exp (-R) ≤ 1 := by rw [← exp_zero,exp_le_exp]; linarith
    have hh := mul_le_of_le_one_right hB he
    linarith only [hh,h.2.2.2.2]
  have hAD : ∀ᶠ R in atTop, 0 < AD R :=
    (hEv.and (hP.eventually_gt_atTop 0)).mono fun _ ⟨h,hpos⟩ => hpos.trans_le h.2.2.2.1
  have hratio : Tendsto (fun R => AW R/AD R) atTop (𝓝 3) := by
    have h := hW.div hD one_ne_zero
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hAD,hP.eventually_gt_atTop 0] with R h h'
    change (AW R/AP R)/(AD R/AP R)=AW R/AD R
    change 0 < AP R at h'
    field_simp [h.ne',h'.ne']
  have hv : Tendsto (fun R => AW R / normal R) atTop (𝓝 (3*(1+1/cosh (2*a)))) := by
    apply (hW.mul (plane_over_normal a)).congr'
    filter_upwards [hP.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with R h hR
    have hN : normal R ≠ 0 := by
      unfold normal planeDiskArea
      exact mul_ne_zero (by positivity) (sub_pos.mpr (one_lt_cosh.mpr hR.ne')).ne'
    change (AW R/AP R)*(AP R/normal R)=AW R/normal R
    change 0 < AP R at h
    field_simp [h.ne',hN]
  have hlog := (continuousAt_log (by positivity : 3*(1+1/cosh (2*a))≠0)).tendsto.comp hv
  have hGrowth : Tendsto (fun R => R⁻¹*log (AW R/normal R)) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul hlog
  refine ⟨hEv.mono (fun _ h => ⟨h.1,h.2.1⟩),hratio,hGrowth,?_⟩
  filter_upwards [hratio.eventually_const_lt (by norm_num : (2:ℝ)<3),hAD] with R h hD
  exact (lt_div_iff₀ hD).mp h

def GrowthCondition (G : Geometry) (S : Set Vec) (w : Vec) : Prop :=
  Filter.liminf (fun R : ℝ => ((R⁻¹*log (G.area (S ∩ closedBall w R)/normal R) : ℝ) : EReal))
    atTop < ⊤

theorem growth_of_limit_zero {G : Geometry} {S : Set Vec} {w : Vec}
    (h : Tendsto (fun R : ℝ => R⁻¹*log (G.area (S ∩ closedBall w R)/normal R)) atTop (𝓝 0)) :
    GrowthCondition G S w := by
  have hh : Tendsto (fun R : ℝ =>
      ((R⁻¹*log (G.area (S ∩ closedBall w R)/normal R) : ℝ) : EReal)) atTop (𝓝 ((0:ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp h
  rw [GrowthCondition,hh.liminf_eq]
  exact EReal.coe_lt_top 0

theorem gromov_1983_asymptotic_minimization_false (G : Geometry) :
    ∃ a b₁ b₂, a=opening 1/2 ∧ 0<b₁ ∧ b₁<1 ∧ 1<b₂ ∧ opening b₁=a ∧ opening b₂=a ∧
      let S := W a b₁ b₂
      let w := center a
      let D := picked (a := a) (b₁ := b₁) (b₂ := b₂)
      w ∈ S ∧ IsClosed S ∧ G.smooth S ∧ G.minimal S ∧ G.ideal S=V a ∧
      G.smoothIdeal (V a) ∧ G.spansIdeal S (V a) ∧ G.coneAsymptotic S (V a) ∧
      (∀ᶠ R in atTop, D R ⊆ closedBall w R ∧ G.spansCut (D R) (S ∩ sphere w R)) ∧
      Tendsto (fun R => G.area (S ∩ closedBall w R)/G.area (D R)) atTop (𝓝 3) ∧
      Tendsto (fun R => R⁻¹*log (G.area (S ∩ closedBall w R)/normal R)) atTop (𝓝 0) ∧
      GrowthCondition G S w ∧ ¬ AsymptoticallyMinimizing G S w := by
  obtain ⟨b₁,b₂,hb,h₁,h₂,ha₁,ha₂⟩ := two_waists
  let a := opening 1 / 2
  have ha : 0<a := div_pos (opening_pos one_pos) two_pos
  have hB := h₁.trans h₂
  obtain ⟨hC,hS,hM,hI,hSI,hSp,hCo⟩ := G.cat_components ha hb hB ha₁ ha₂
  obtain ⟨hspan,hratio,hgrowth,hbad⟩ := G.asymptotic_comparison ha hb hB ha₁ ha₂
  refine ⟨a,b₁,b₂,rfl,hb,h₁,h₂,ha₁,ha₂,center_mem,hC,hS,hM,hI,hSI,hSp,hCo,
    hspan,hratio,hgrowth,growth_of_limit_zero hgrowth,?_⟩
  intro h
  have h' := h 1 one_pos
  obtain ⟨R,⟨hsub,hbnd⟩,hlt,hm⟩ := (hspan.and (hbad.and h')).exists
  have hc := hm _ hsub hbnd
  linarith only [hc,hlt]

#print axioms Geometry.asymptotic_comparison
#print axioms gromov_1983_asymptotic_minimization_false

end
end GromovArea
