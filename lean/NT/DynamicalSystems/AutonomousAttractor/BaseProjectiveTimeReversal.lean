import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFullFiberLimit

namespace AutonomousStrange.BaseProjective

open Set Function MeasureTheory
noncomputable section

/-- Reflect the projective angle through the quarter-circle. -/
def reverseFiberAngle (x : UnitAddCircle) : UnitAddCircle := ((1/2:ℝ):UnitAddCircle)-x

private def swapPlane (v : ℂ) : ℂ := Complex.I*(starRingEnd ℂ v)

private theorem swapPlane_norm (v : ℂ) : ‖swapPlane v‖=‖v‖ := by
  simp only [swapPlane,norm_mul,Complex.norm_I,Complex.norm_conj,one_mul]

private theorem swapPlane_ne {v : ℂ} (hv : v≠0) : swapPlane v≠0 := by
  apply norm_ne_zero_iff.mp
  rw [swapPlane_norm]
  exact norm_ne_zero_iff.mpr hv

private theorem swapPlane_stretch_cancel (a : Pos) (v : ℂ) :
    planeStretch a (swapPlane (planeStretch a v))=swapPlane v := by
  apply Complex.ext <;>
    simp [swapPlane,planeStretch,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      ←mul_assoc,a.2.ne',inv_mul_cancel₀,mul_inv_cancel₀]

private theorem phaseCircle_neg (x : UnitAddCircle) : phaseCircle (-x)=(phaseCircle x)⁻¹ := by
  simp only [phaseCircle,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_neg]

private theorem circleLine_conj {v : ℂ} (hv : v≠0) :
    circleLine (starRingEnd ℂ v) ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hv) = -circleLine v hv := by
  apply phaseCircle.injective
  rw [phaseCircle_neg,phaseCircle_line,phaseCircle_line]
  apply Subtype.ext
  simp only [coe_lineUnit,Circle.coe_inv,Complex.conj_conj,inv_div]

private theorem circleLine_I :
    circleLine Complex.I Complex.I_ne_zero=((1/2:ℝ):UnitAddCircle) := by
  have hu : unitVector (1/2)=Complex.I := by
    have he : Real.pi*(1/2)=Real.pi/2 := by ring
    apply Complex.ext
    · rw [(unitVector_parts (1/2)).1,he,Real.cos_pi_div_two,Complex.I_re]
    · rw [(unitVector_parts (1/2)).2,he,Real.sin_pi_div_two,Complex.I_im]
  simpa only [hu] using circleLine_unitVector (1/2)

private theorem circleLine_swap {v : ℂ} (hv : v≠0) :
    circleLine (swapPlane v) (swapPlane_ne hv)=reverseFiberAngle (circleLine v hv) := by
  have hStar : starRingEnd ℂ v≠0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hv
  change circleLine (Complex.I*(starRingEnd ℂ v)) (mul_ne_zero Complex.I_ne_zero hStar)=_
  rw [circleLine_mul Complex.I_ne_zero hStar,circleLine_I,circleLine_conj hv,reverseFiberAngle,sub_eq_add_neg]

private theorem circleLine_stretch' (a : Pos) (v : ℂ) (hv : v≠0) :
    circleLine (planeStretch a v) (planeStretch_ne a hv)=stretch a (circleLine v hv) := by
  apply phaseCircle.injective
  rw [phaseCircle_line,lineUnit_stretch]
  change _ = phaseCircle (phaseCircle.symm (mobius (stretchParameter a) (phaseCircle (circleLine v hv))))
  rw [phaseCircle.apply_symm_apply,phaseCircle_line]

/-- The fiber part of the reversing map swaps the two real
coordinates after stretching. The underlying matrices satisfy
(SQS=Q) for the diagonal stretch and coordinate swap. -/
def fiberReversor (a : Pos) (x : UnitAddCircle) : UnitAddCircle := reverseFiberAngle (stretch a x)

theorem stretch_fiberReversor (a : Pos) (x : UnitAddCircle) :
    stretch a (fiberReversor a x)=reverseFiberAngle x := by
  let v := representativeVector x
  let w := planeStretch a v
  have hv : v≠0 := representativeVector_ne x
  have hw : w≠0 := planeStretch_ne a hv
  have hLine : circleLine w hw=stretch a x :=
    (circleLine_stretch' a v hv).trans (congrArg (stretch a) (representativeVector_line x))
  have hSwap : circleLine (swapPlane w) (swapPlane_ne hw)=fiberReversor a x :=
    (circleLine_swap hw).trans (congrArg reverseFiberAngle hLine)
  have hCancel : planeStretch a (swapPlane w)=swapPlane v := swapPlane_stretch_cancel a v
  calc
    _ = circleLine (planeStretch a (swapPlane w)) (planeStretch_ne a (swapPlane_ne hw)) := by
      rw [circleLine_stretch' a (swapPlane w) (swapPlane_ne hw),hSwap]
    _ = circleLine (swapPlane v) (swapPlane_ne hv) := by
      congr 1
    _ = _ := (circleLine_swap hv).trans (congrArg reverseFiberAngle (representativeVector_line x))

theorem fiberReversor_involutive (a : Pos) : Function.Involutive (fiberReversor a) := by
  intro x
  unfold fiberReversor at *
  have h := stretch_fiberReversor a x
  unfold fiberReversor at h
  rw [h,reverseFiberAngle,reverseFiberAngle,sub_sub_cancel]

theorem sine_reverseFiberAngle (θ : UnitAddCircle) :
    BaseSine.forcing (reverseFiberAngle θ)=BaseSine.forcing θ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
  unfold reverseFiberAngle BaseSine.forcing
  rw [←AddCircle.coe_sub,BaseSine.sine_coe,BaseSine.sine_coe,
    show 2*Real.pi*(1/2-r)=Real.pi-2*Real.pi*r by ring,Real.sin_pi_sub]

def baseReversor (α : ℝ) (θ : UnitAddCircle) : UnitAddCircle :=
  (α:UnitAddCircle)+reverseFiberAngle θ

def projectiveReversor (p : Parameter) (z : Torus) : Torus :=
  (baseReversor p.1 z.1,fiberReversor p.2.1 z.2)

theorem projectiveReversor_involutive (p : Parameter) : Function.Involutive (projectiveReversor p) := by
  intro z
  apply Prod.ext
  · change baseReversor p.1 (baseReversor p.1 z.1)=z.1
    unfold baseReversor reverseFiberAngle
    abel
  · exact fiberReversor_involutive p.2.1 z.2

theorem projectiveReversor_continuous (p : Parameter) : Continuous (projectiveReversor p) := by
  have h₁ : Continuous (baseReversor p.1) :=
    continuous_const.add (continuous_const.sub (continuous_id : Continuous (@id UnitAddCircle)))
  have h₂ : Continuous (fiberReversor p.2.1) :=
    continuous_const.sub (stretch p.2.1).continuous
  exact (h₁.comp continuous_fst).prodMk (h₂.comp continuous_snd)

theorem projectiveReversor_baseReturn (p : Parameter) (z : Torus) :
    projectiveReversor p (baseReturn p z)=(baseReturn p).symm (projectiveReversor p z) := by
  have hθ : baseReversor p.1 z.1-(p.1:UnitAddCircle)=reverseFiberAngle z.1 := by
    unfold baseReversor
    abel
  apply Prod.ext
  · change baseReversor p.1 (z.1+(p.1:UnitAddCircle))=baseReversor p.1 z.1-(p.1:UnitAddCircle)
    unfold baseReversor reverseFiberAngle
    abel
  · change fiberReversor p.2.1 (stretch p.2.1 z.2+BaseSine.forcing z.1+(p.2.2:UnitAddCircle))=
      (stretch p.2.1).symm (fiberReversor p.2.1 z.2-(p.2.2:UnitAddCircle)-
        BaseSine.forcing (baseReversor p.1 z.1-(p.1:UnitAddCircle)))
    apply (stretch p.2.1).injective
    rw [stretch_fiberReversor,(stretch p.2.1).apply_symm_apply,hθ,sine_reverseFiberAngle]
    unfold fiberReversor reverseFiberAngle
    abel

theorem baseReversor_measurePreserving (α : ℝ) :
    MeasurePreserving (baseReversor α) (volume : Measure UnitAddCircle) volume := by
  have h := (measurePreserving_add_right volume ((α:UnitAddCircle)+((1/2:ℝ):UnitAddCircle))).comp
    (Measure.measurePreserving_neg (volume : Measure UnitAddCircle))
  have he : (fun θ : UnitAddCircle => -θ+((α:UnitAddCircle)+((1/2:ℝ):UnitAddCircle)))=baseReversor α := by
    funext θ
    unfold baseReversor reverseFiberAngle
    abel
  exact he ▸ h

private theorem planeStep_norm_eq_stretch (p : Parameter) (θ : UnitAddCircle) (v : ℂ) :
    ‖planeStep p θ v‖=‖planeStretch p.2.1 v‖ := by
  rw [planeStep,norm_mul,Circle.norm_coe,one_mul]

/-- The original expanding band and its reflection under the
reversor are disjoint for the actual large stretch. Two unit
vectors in the expanding band would both be shortened by the
plane stretch; their corresponding stretch factors under
reversal are reciprocal. -/
theorem fiberReversor_expanding_disjoint (b : ℝ) (hb₀ : 0<b) (hb : 24≤b)
    {x : UnitAddCircle} (hx : x∈firstExpanding b) :
    fiberReversor (scaleAnisotropy b hb₀) x∉firstExpanding b := by
  intro hy
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (0,a,0)
  let v := representativeVector x
  let w := planeStretch a v
  let z := swapPlane w
  have hv : v≠0 := representativeVector_ne x
  have hw : w≠0 := planeStretch_ne a hv
  have hz : z≠0 := swapPlane_ne hw
  have hLine : circleLine z hz=fiberReversor a x :=
    (circleLine_swap hw).trans (congrArg reverseFiberAngle
      ((circleLine_stretch' a v hv).trans (congrArg (stretch a) (representativeVector_line x))))
  have hW : ‖w‖≤2/b := by
    have h := firstStep_norm_on_E b hb₀ (by linarith) 0 0 0 (representativeAngle x)
      ((representativeAngle_projects x).symm ▸ hx)
    simpa only [planeStep_norm_eq_stretch] using h
  have hY : ‖planeStretch a (representativeVector (fiberReversor a x))‖≤2/b := by
    have h := firstStep_norm_on_E b hb₀ (by linarith) 0 0 0 (representativeAngle (fiberReversor a x))
      ((representativeAngle_projects _).symm ▸ hy)
    simpa only [planeStep_norm_eq_stretch] using h
  have hNorm := planeStep_norm_on_line p 0 hz _ hLine
  rw [planeStep_norm_eq_stretch,planeStep_norm_eq_stretch] at hNorm
  change ‖planeStretch a z‖=‖z‖*‖planeStretch a (representativeVector (fiberReversor a x))‖ at hNorm
  have hzNorm : ‖z‖=‖w‖ := swapPlane_norm _
  have hOne : ‖planeStretch a z‖=1 := by
    change ‖planeStretch a (swapPlane (planeStretch a v))‖=1
    rw [swapPlane_stretch_cancel,swapPlane_norm]
    exact representativeVector_norm x
  rw [hOne,hzNorm] at hNorm
  have hle := mul_le_mul hW hY (norm_nonneg _) (by positivity : 0≤2/b)
  rw [←hNorm] at hle
  have hHalf : 2/b≤1/2 := (div_le_iff₀ hb₀).mpr (by linarith)
  nlinarith only [hle,hHalf,show 0≤2/b from by positivity]

#print axioms projectiveReversor_involutive
#print axioms projectiveReversor_baseReturn
#print axioms baseReversor_measurePreserving
#print axioms fiberReversor_expanding_disjoint

end
end AutonomousStrange.BaseProjective
