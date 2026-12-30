import NT.Analysis.CrackSupport.JumpBridge
import NT.Analysis.CrackSupport.Scales

namespace MumfordShah

open Set Filter MeasureTheory Real
open scoped Topology

/-- The inputs furnished by the reference refit and the planar coarea
transport inequality. All vertical assertions are almost everywhere. -/
structure NotchSlices (μ h ε M : ℝ) where
  c : ℝ
  y₀ : ℝ
  J : ℝ
  l : ℝ
  r : ℝ
  jumpLower : 1/μ ≤ J
  jump : |r-l|=J
  L : ℝ → ℝ
  R : ℝ → ℝ
  continuous_L : Continuous L
  continuous_R : Continuous R
  leftSlope : ∀ x ∈ Icc (c-1/(16*μ)) c, |L x-l|≤2*|x-c|
  rightSlope : ∀ x ∈ Icc c (c+1/(16*μ)), |R x-r|≤2*|x-c|
  slice : ℝ → Piece
  energy : ℝ → ℝ
  integrable : IntervalIntegrable energy volume (y₀-h) (y₀+h)
  energyUpper : (∫ y in (y₀-h)..(y₀+h), energy y) ≤ M
  transport : ∀ᵐ y ∂volume.restrict (Icc (y₀-h) (y₀+h)),
    (∫ x in (c-1/(16*μ))..c, |(slice y).f x-L x|) +
      (∫ x in c..(c+1/(16*μ)), |(slice y).f x-R x|) ≤ ε
  horizontal : ∀ᵐ y ∂volume.restrict (Icc (y₀-h) (y₀+h)),
    (∫ x in (c-1/(16*μ))..(c+1/(16*μ)), ((slice y).d x)^2) ≤ energy y

/-- The one-dimensional bridge gives a quantitative planar energy lower
bound after integrating through the actual notch height. -/
theorem notch_energy_lower {μ h ε M : ℝ} (hμ : 0<μ) (hh : 0<h) (hε : 0<ε)
    (hsmall : 256*ε*μ^2≤1) (P : NotchSlices μ h ε M) :
    (2*h)*(P.J^3/(128*ε)) ≤ M := by
  let d := 1/(16*μ)
  let w := 16*ε/P.J
  have hd : 0<d := by dsimp [d]; positivity
  have hJ : 0<P.J := (by positivity : 0<1/μ).trans_le P.jumpLower
  have hw : 0<w := by dsimp [w]; positivity
  have hwd : w≤d := by
    have h1 : 1 ≤ μ*P.J := by
      have hz := mul_le_mul_of_nonneg_left P.jumpLower hμ.le
      rw [mul_one_div,div_self hμ.ne'] at hz
      exact hz
    dsimp [w,d]
    apply (div_le_div_iff₀ hJ (by positivity)).mpr
    have h2 := mul_le_mul_of_nonneg_left (hsmall.trans h1) (by positivity : 0≤μ⁻¹)
    field_simp [hμ.ne'] at h2
    nlinarith only [h2]
  have hwJ : w≤P.J/16 := hwd.trans (by
    rw [show d=(1/μ)/16 by unfold d; ring]
    exact div_le_div_of_nonneg_right P.jumpLower (by norm_num))
  have hεw : ε=w*P.J/16 := by dsimp [w]; field_simp [hJ.ne']
  have hE : (fun _ => P.J^3/(128*ε)) ≤ᵐ[volume.restrict (Icc (P.y₀-h) (P.y₀+h))] P.energy := by
    filter_upwards [P.transport,P.horizontal] with y hy hy'
    let u := P.slice y
    have hxL : Continuous (fun x => |u.f x-P.L x|) := (u.continuous.sub P.continuous_L).abs
    have hxR : Continuous (fun x => |u.f x-P.R x|) := (u.continuous.sub P.continuous_R).abs
    have ha : P.c-d≤P.c-w := by linarith only [hwd]
    have hb : P.c+w≤P.c+d := by linarith only [hwd]
    have hac : P.c-w≤P.c := by linarith only [hw]
    have hbc : P.c≤P.c+w := by linarith only [hw]
    have hIₗ := intervalIntegral.integral_mono_interval (μ:=volume) ha hac le_rfl
      (Eventually.of_forall (fun x => abs_nonneg (u.f x-P.L x)))
      (hxL.intervalIntegrable (P.c-d) P.c)
    have hIᵣ := intervalIntegral.integral_mono_interval (μ:=volume) le_rfl hbc hb
      (Eventually.of_forall (fun x => abs_nonneg (u.f x-P.R x)))
      (hxR.intervalIntegrable P.c (P.c+d))
    have hclose := (add_le_add hIₗ hIᵣ).trans hy
    have hL (x : ℝ) (hx : x ∈ Icc (P.c-w) P.c) : |P.L x-P.l|≤2*|x-P.c| :=
      P.leftSlope x ⟨ha.trans hx.1,hx.2⟩
    have hR (x : ℝ) (hx : x ∈ Icc P.c (P.c+w)) : |P.R x-P.r|≤2*|x-P.c| :=
      P.rightSlope x ⟨hx.1,hx.2.trans hb⟩
    have hbridge := jump_bridge_energy hw hJ hεw hwJ P.jump u P.continuous_L
      P.continuous_R hL hR hclose
    have hI := intervalIntegral.integral_mono_interval (μ:=volume) ha (hac.trans hbc) hb
      (Eventually.of_forall (fun x => sq_nonneg (u.d x)))
      ((u.continuous_d.pow 2).intervalIntegrable (P.c-d) (P.c+d))
    exact hbridge.trans (hI.trans hy')
  have hheight : P.y₀-h≤P.y₀+h := by linarith only [hh]
  have hconst : IntervalIntegrable (fun _ : ℝ => P.J^3/(128*ε)) volume
      (P.y₀-h) (P.y₀+h) := continuous_const.intervalIntegrable _ _
  have hi := (intervalIntegral.integral_mono_ae_restrict hheight hconst P.integrable hE).trans P.energyUpper
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show P.y₀+h-(P.y₀-h)=2*h by ring] at hi
  exact hi

/-- At the paper's dyadic scales no bounded-energy
notch-avoiding slice family can satisfy the small-excess transport bound. -/
theorem large_notch_obstruction {C M : ℝ} (hC : 0<C) :
    ∀ᶠ j : ℕ in atTop,
      ¬Nonempty (NotchSlices (fidelity (dyadicScale j)) (notchHalfHeight (dyadicScale j))
        (C*fidelity (dyadicScale j)*sqrt (gap (dyadicScale j))) M) := by
  have hD : 0<1/(64*C) := by positivity
  have hh := simultaneous_scales (C:=0) (M:=M) hD
  have hww := (window_scale_decays.const_mul (256*C)).comp dyadicScale_diverges
  rw [mul_zero] at hww
  have hww' := hww.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hh,hww'] with j hj hjw
  rintro ⟨P⟩
  let t := dyadicScale j
  let μ := fidelity t
  let h := notchHalfHeight t
  let ε := C*μ*sqrt (gap t)
  have ht : 0<t := by unfold t dyadicScale; positivity
  have hμ : 0<μ := by unfold μ fidelity; positivity
  have h₀ : 0<h := by unfold h notchHalfHeight fidelity; positivity
  have hs : 0<sqrt (gap t) := sqrt_pos.2 hj.1
  have hε : 0<ε := by unfold ε; positivity
  have hWin : 256*ε*μ^2≤1 := by
    change (256*C)*(μ^3*sqrt (gap t))<1 at hjw
    have he : 256*ε*μ^2=(256*C)*(μ^3*sqrt (gap t)) := by unfold ε; ring
    rw [he]
    exact hjw.le
  have hp := notch_energy_lower hμ h₀ hε hWin P
  have hpow : (1/μ)^3 ≤ P.J^3 := by gcongr; exact P.jumpLower
  have hlo : (2*h)*((1/μ)^3/(128*ε)) ≤ M := by
    have h1 := div_le_div_of_nonneg_right hpow (by positivity : 0≤128*ε)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤2*h)).trans hp
  have heq : (2*h)*((1/μ)^3/(128*ε)) =
      (1/(64*C))*(h*(μ^4)⁻¹/sqrt (gap t)) := by
    unfold ε
    field_simp [hμ.ne',hC.ne',hs.ne']
    ring
  rw [heq] at hlo
  exact (not_lt_of_ge hlo) hj.2.2

#print axioms notch_energy_lower
#print axioms large_notch_obstruction

end MumfordShah
