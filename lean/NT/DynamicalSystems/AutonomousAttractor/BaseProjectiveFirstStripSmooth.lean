import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherEndpoints

namespace AutonomousStrange.BaseProjective

open Set Function Filter
open scoped Topology
noncomputable section

/-- A smooth circle-valued germ represented by a real lift on a
neighborhood of its source point. The source supports joint variations. -/
def SmoothAngleAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E→UnitAddCircle) (z : E) : Prop :=
  ∃ f : E→ℝ, ContDiffAt ℝ chartSmoothOrder f z ∧
    ∀ᶠ u in 𝓝 z, (f u:UnitAddCircle)=F u

section SmoothAngle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
variable {F G : E→UnitAddCircle} {f : E→ℝ}

theorem SmoothAngleAt.of_real (hf : ContDiffAt ℝ chartSmoothOrder f z) :
    SmoothAngleAt (fun u => (f u:UnitAddCircle)) z :=
  ⟨f,hf,Eventually.of_forall (fun _ => rfl)⟩

theorem SmoothAngleAt.const (z : E) (x : UnitAddCircle) :
    SmoothAngleAt (fun _ => x) z := by
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨fun _ => v,contDiffAt_const,Eventually.of_forall (fun _ => hv)⟩

theorem SmoothAngleAt.add (hF : SmoothAngleAt F z) (hG : SmoothAngleAt G z) :
    SmoothAngleAt (fun u => F u+G u) z := by
  obtain ⟨f,hf,hF⟩ := hF
  obtain ⟨g,hg,hG⟩ := hG
  refine ⟨fun u => f u+g u,hf.add hg,?_⟩
  filter_upwards [hF,hG] with u hu hv
  rw [AddCircle.coe_add,hu,hv]

theorem SmoothAngleAt.sub (hF : SmoothAngleAt F z) (hG : SmoothAngleAt G z) :
    SmoothAngleAt (fun u => F u-G u) z := by
  obtain ⟨f,hf,hF⟩ := hF
  obtain ⟨g,hg,hG⟩ := hG
  refine ⟨fun u => f u-g u,hf.sub hg,?_⟩
  filter_upwards [hF,hG] with u hu hv
  rw [AddCircle.coe_sub,hu,hv]

theorem SmoothAngleAt.stretch (hF : SmoothAngleAt F z) (a : Pos) :
    SmoothAngleAt (fun u => stretch a (F u)) z := by
  obtain ⟨f,hf,hF⟩ := hF
  refine ⟨fun u => pureStretchLift a (f z) (f u),
    (pureStretchLift_contDiffAt a (f z)).comp z hf,?_⟩
  filter_upwards [hf.continuousAt.eventually (pureStretchLift_represents a (f z)),hF]
    with u hu hv
  rw [hu,hv]

/-- The real chart used in the strip comparison is smooth wherever the
circle value lies in its open quarter-circle window. -/
theorem SmoothAngleAt.smallAngleLift_contDiffAt (hF : SmoothAngleAt F z) (hz : dist (F z) 0 < 1/4) :
    ContDiffAt ℝ chartSmoothOrder (fun u => smallAngleLift (F u)) z := by
  obtain ⟨f,hf,hF⟩ := hF
  let g (u : E) := smallAngleLift (F z)+(f u-f z)
  have hg : ContDiffAt ℝ chartSmoothOrder g z :=
    contDiffAt_const.add (hf.sub contDiffAt_const)
  obtain ⟨hrep,hsize⟩ := smallAngleLift_exact hz le_rfl
  have hgsmall : ∀ᶠ u in 𝓝 z, |g u| < (1/4:ℝ) := by
    have hgz : |g z| < (1/4:ℝ) := by
      simpa only [g,sub_self,add_zero] using hsize.trans_lt hz
    exact hg.continuousAt.abs.eventually (gt_mem_nhds hgz)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hgsmall,hF] with u hu hFu
  have he : (g u:UnitAddCircle)=F u := by
    change ((smallAngleLift (F z)+(f u-f z):ℝ):UnitAddCircle)=F u
    rw [AddCircle.coe_add,AddCircle.coe_sub,hrep,hFu,hF.self_of_nhds]
    abel
  have hp := Real.pi_pos
  have h₁ : -(Real.pi/2) ≤ (2*Real.pi)*g u := by
    have hd := mul_le_mul_of_nonneg_left (abs_lt.mp hu).1.le (by positivity : 0≤2*Real.pi)
    linarith only [hd]
  have h₂ : (2*Real.pi)*g u ≤ Real.pi/2 := by
    have hd := mul_le_mul_of_nonneg_left (abs_lt.mp hu).2.le (by positivity : 0≤2*Real.pi)
    linarith only [hd]
  change smallAngleLift (F u)=g u
  rw [← he,smallAngleLift,BaseSine.sine_coe,sineInverse,Real.arcsin_sin h₁ h₂]
  exact mul_div_cancel_left₀ _ (by positivity : 2*Real.pi≠0)

private theorem smooth_fiberForward (α : ℝ) (a : Pos) {r τ : E→ℝ}
    (hr : ContDiffAt ℝ chartSmoothOrder r z) (hτ : ContDiffAt ℝ chartSmoothOrder τ z)
    (hF : SmoothAngleAt F z) :
    SmoothAngleAt (fun u => fiberForward (α,a,τ u) (r u:UnitAddCircle) (F u)) z := by
  have hs := sineReal_contDiff.contDiffAt.comp z hr
  exact ((hF.stretch a).add (SmoothAngleAt.of_real hs)).add (SmoothAngleAt.of_real hτ)

private theorem smooth_fiberBackward (α : ℝ) (a : Pos) {r τ : E→ℝ}
    (hr : ContDiffAt ℝ chartSmoothOrder r z) (hτ : ContDiffAt ℝ chartSmoothOrder τ z)
    (hF : SmoothAngleAt F z) :
    SmoothAngleAt (fun u => fiberBackward (α,a,τ u) (r u:UnitAddCircle) (F u)) z := by
  have hs := sineReal_contDiff.contDiffAt.comp z hr
  have hg := ((hF.sub (SmoothAngleAt.of_real hτ)).sub (SmoothAngleAt.of_real hs)).stretch
    (reciprocalPos a)
  simpa only [fiberBackward,BaseSine.forcing,← stretch_inverse_point] using hg

theorem smoothAngleAt_forward_iterate (α : ℝ) (a : Pos) {r τ : E→ℝ}
    (hr : ContDiffAt ℝ chartSmoothOrder r z) (hτ : ContDiffAt ℝ chartSmoothOrder τ z)
    (x : UnitAddCircle) (n : ℕ) :
    SmoothAngleAt
      (fun u => (((baseReturn (α,a,τ u))^[n]) ((r u:UnitAddCircle),x)).2) z := by
  induction n with
  | zero => exact SmoothAngleAt.const z x
  | succ n ih =>
    have he (u : E) : phaseOrbit (α,a,τ u) (r u:UnitAddCircle) n =
        ((r u+(n:ℝ)*α:ℝ):UnitAddCircle) := by
      rw [phaseOrbit,AddCircle.coe_add,← nsmul_eq_mul,AddCircle.coe_nsmul]
    simpa only [baseReturn_succ_fiber,he] using
      smooth_fiberForward α a (hr.add contDiffAt_const : ContDiffAt ℝ chartSmoothOrder
        (fun u => r u+(n:ℝ)*α) z) hτ ih

theorem smoothAngleAt_backward_iterate (α : ℝ) (a : Pos) {r τ : E→ℝ}
    (hr : ContDiffAt ℝ chartSmoothOrder r z) (hτ : ContDiffAt ℝ chartSmoothOrder τ z)
    (x : UnitAddCircle) (n : ℕ) :
    SmoothAngleAt
      (fun u => (((baseReturn (α,a,τ u)).symm^[n]) ((r u:UnitAddCircle),x)).2) z := by
  induction n with
  | zero => exact SmoothAngleAt.const z x
  | succ n ih =>
    have he (u : E) : backPhaseOrbit (α,a,τ u) (r u:UnitAddCircle) (n+1) =
        ((r u-((n+1:ℕ):ℝ)*α:ℝ):UnitAddCircle) := by
      rw [backPhaseOrbit,AddCircle.coe_sub,← nsmul_eq_mul,AddCircle.coe_nsmul]
    simpa only [baseReturn_symm_succ_fiber,he] using
      smooth_fiberBackward α a (hr.sub contDiffAt_const : ContDiffAt ℝ chartSmoothOrder
        (fun u => r u-((n+1:ℕ):ℝ)*α) z) hτ ih

end SmoothAngle

/-- Uncurried strip difference. The first coordinate is twist, the
second is the lifted base phase. -/
def firstStripDifferencePair (α : ℝ) (a : Pos) (x y : UnitAddCircle) (M : ℕ)
    (z : ℝ×ℝ) : ℝ :=
  firstStripGraphDifference α a id (fun _ => z.1) x y M z.2

/-- The actual strip difference is jointly smooth in phase and twist,
by composing the local lift of each projective stretch. -/
theorem firstStripDifferencePair_contDiffAt (b α τ u : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    (hu : (u:UnitAddCircle)∈firstCritical b τ)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    ContDiffAt ℝ chartSmoothOrder
      (firstStripDifferencePair α (scaleAnisotropy b (by linarith)) x y M) (τ,u) := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let z : ℝ×ℝ := (τ,u)
  let rF (z : ℝ×ℝ) := z.2-((M-1:ℕ):ℝ)*α
  let rB (z : ℝ×ℝ) := z.2+((M+1:ℕ):ℝ)*α
  have hrF : ContDiffAt ℝ chartSmoothOrder rF z := contDiffAt_snd.sub contDiffAt_const
  have hrB : ContDiffAt ℝ chartSmoothOrder rB z := contDiffAt_snd.add contDiffAt_const
  have hτ' : ContDiffAt ℝ chartSmoothOrder (Prod.fst : ℝ×ℝ→ℝ) z := contDiffAt_fst
  have hF := smoothAngleAt_forward_iterate α a hrF hτ' x M
  have hB := smoothAngleAt_backward_iterate α a hrB hτ' y M
  exact (hF.smallAngleLift_contDiffAt
    (firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hx hM hτ hu hNR)).sub
    (hB.smallAngleLift_contDiffAt
      (firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hy M hu hNR))

#print axioms SmoothAngleAt.smallAngleLift_contDiffAt
#print axioms smoothAngleAt_forward_iterate
#print axioms smoothAngleAt_backward_iterate
#print axioms firstStripDifferencePair_contDiffAt

end
end AutonomousStrange.BaseProjective
