import NT.DynamicalSystems.AutonomousAttractor.ResponseTriangularGrowth
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSelection

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology NNReal
noncomputable section

open ResponseTriangular

abbrev SectionState := (UnitAddCircle × UnitAddCircle) × (UnitAddCircle × ℝ)

/-- The full section return E on (θ, φ, x, u), with the two phases first. -/
def sectionReturn (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : SectionState) : SectionState :=
  let f := baseReturn p (q.1.1,q.2.1)
  ((f.1,q.1.2+(β:UnitAddCircle)),(f.2,
    responseChoiceRho i*q.2.2+responseChoiceForce i q.1.1 q.2.1))

def reduceSection (q : V) : SectionState :=
  (((q.1.1:UnitAddCircle),(q.1.2:UnitAddCircle)),((q.2.1:UnitAddCircle),q.2.2))

def forceLift (i : SmoothResponseChoice) (x : ℝ×ℝ) : ℝ :=
  responseChoiceForce i (x.1:UnitAddCircle) (x.2:UnitAddCircle)

def forceDerivative (i : SmoothResponseChoice) (q : V) : (ℝ×ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (forceLift i) (q.1.1,q.2.1)

def forceTheta (i : SmoothResponseChoice) (q : V) : ℝ := forceDerivative i q (1,0)
def forceFiber (i : SmoothResponseChoice) (q : V) : ℝ := forceDerivative i q (0,1)

def fiberB (p : Parameter) (q : V) : ℝ := fiberJacobian p (q.1.1:UnitAddCircle) 1 q.2.1
def phaseB (q : V) : ℝ := BaseSine.slope (q.1.1:UnitAddCircle)

def fiberTarget (p : Parameter) (q : V) : ℝ :=
  (AddCircle.equivIco 1 0 (iterFiber p (q.1.1:UnitAddCircle) 1 (q.2.1:UnitAddCircle))).val

theorem fiberTarget_coe (p : Parameter) (q : V) :
    (fiberTarget p q : UnitAddCircle) = iterFiber p (q.1.1:UnitAddCircle) 1 (q.2.1:UnitAddCircle) :=
  (AddCircle.equivIco 1 0).symm_apply_apply _

/-- Use a centered angular lift for the fiber and undo its centering
with the sine phase difference. The value at q₀ fixes the output chart. -/
def sectionLift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q₀ q : V) : V :=
  ((q.1.1+p.1,q.1.2+β),
    (fiberTarget p q₀+angularLift p (q₀.1.1:UnitAddCircle) 1 q₀.2.1 q.2.1+
      (BaseSine.sine (q.1.1:UnitAddCircle)-BaseSine.sine (q₀.1.1:UnitAddCircle)),
      responseChoiceRho i*q.2.2+forceLift i (q.1.1,q.2.1)))

theorem sectionLift_represents (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q₀ : V) :
    ∀ᶠ q : V in 𝓝 q₀, reduceSection (sectionLift p β i q₀ q) = sectionReturn p β i (reduceSection q) := by
  have hx : Tendsto (fun q : V => q.2.1) (𝓝 q₀) (𝓝 q₀.2.1) :=
    continuous_snd.fst.continuousAt
  filter_upwards [hx.eventually (angularLift_represents p (q₀.1.1:UnitAddCircle) 1 q₀.2.1)] with q h
  apply Prod.ext
  · apply Prod.ext <;> simp only [sectionLift,sectionReturn,reduceSection,baseReturn_phase,AddCircle.coe_add]
  · apply Prod.ext
    · have hAng : (fiberTarget p q₀:UnitAddCircle) +
          (angularLift p (q₀.1.1:UnitAddCircle) 1 q₀.2.1 q.2.1:UnitAddCircle) =
          iterFiber p (q₀.1.1:UnitAddCircle) 1 (q.2.1:UnitAddCircle) := by
        rw [fiberTarget_coe,← h]
      simp only [sectionLift,sectionReturn,reduceSection,AddCircle.coe_add,AddCircle.coe_sub]
      rw [hAng]
      simp only [iterFiber,iterate_one]
      change (stretch p.2.1 (q.2.1:UnitAddCircle)+(BaseSine.sine (q₀.1.1:UnitAddCircle):UnitAddCircle)
        +(p.2.2:UnitAddCircle))+
        ((BaseSine.sine (q.1.1:UnitAddCircle):UnitAddCircle)-
          (BaseSine.sine (q₀.1.1:UnitAddCircle):UnitAddCircle)) =
        stretch p.2.1 (q.2.1:UnitAddCircle)+(BaseSine.sine (q.1.1:UnitAddCircle):UnitAddCircle)
          +(p.2.2:UnitAddCircle)
      abel
    · rfl

def forceArgs : V →L[ℝ] ℝ × ℝ := thetaCLM.prod fiberCLM

theorem decompose_force_deriv (A : (ℝ×ℝ) →L[ℝ] ℝ) :
    A.comp forceArgs = A (1,0) • thetaCLM+A (0,1) • fiberCLM := by
  apply ContinuousLinearMap.ext
  intro q
  change A (q.1.1,q.2.1)=A (1,0)*q.1.1+A (0,1)*q.2.1
  have h : (q.1.1,q.2.1) = q.1.1 • ((1,0):ℝ×ℝ)+q.2.1 • ((0,1):ℝ×ℝ) := by
    ext <;> simp [smul_eq_mul]
  rw [h,map_add,A.map_smul,A.map_smul]
  simp only [smul_eq_mul,mul_comm]

private theorem comp_real_proj {f : ℝ→ℝ} {a : ℝ} {q : V} (P : V→L[ℝ] ℝ)
    (h : HasDerivAt f a (P q)) :
    HasFDerivAt (fun z => f (P z)) (a • P) q := by
  have he : (ContinuousLinearMap.toSpanSingleton ℝ a).comp P = a • P := by
    apply ContinuousLinearMap.ext
    intro z
    simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
  have hd := h.hasFDerivAt.comp q P.hasFDerivAt
  rw [he] at hd
  exact hd

/-- Derivative of the actual one-return local lift. -/
theorem sectionLift_deriv (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) :
    HasFDerivAt (sectionLift p β i q) (step (responseChoiceRho i)
      (fiberB p q) (phaseB q) (forceTheta i q) (forceFiber i q)) q := by
  have h₁ := (phaseCLM.hasFDerivAt (x := q)).add_const (p.1,β)
  have hA := comp_real_proj fiberCLM (angularLift_deriv p (q.1.1:UnitAddCircle) 1 q.2.1)
  have hB := comp_real_proj thetaCLM (BaseSine.slope_is_derivative q.1.1)
  have hx := ((hA.const_add (fiberTarget p q)).add hB).sub_const (BaseSine.sine (q.1.1:UnitAddCircle))
  have hD : HasFDerivAt (forceLift i) (forceDerivative i q) (forceArgs q) :=
    ((responseChoiceForce_smooth i).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hf := hD.comp q forceArgs.hasFDerivAt
  rw [decompose_force_deriv] at hf
  have hu := ((responseCLM.hasFDerivAt (x := q)).const_smul (responseChoiceRho i)).add hf
  unfold sectionLift step
  refine h₁.prodMk ?_
  refine HasFDerivAt.prodMk ?_ ?_
  · have hx' : HasFDerivAt (fun z : V => fiberTarget p q+
        angularLift p (q.1.1:UnitAddCircle) 1 q.2.1 z.2.1+
        BaseSine.sine (z.1.1:UnitAddCircle)-BaseSine.sine (q.1.1:UnitAddCircle))
        (fiberB p q • fiberCLM+phaseB q • thetaCLM) q := hx
    have he : (fun z : V => fiberTarget p q+
        angularLift p (q.1.1:UnitAddCircle) 1 q.2.1 z.2.1+
        BaseSine.sine (z.1.1:UnitAddCircle)-BaseSine.sine (q.1.1:UnitAddCircle)) =
        (fun z : V => fiberTarget p q+angularLift p (q.1.1:UnitAddCircle) 1 q.2.1 z.2.1+
          (BaseSine.sine (z.1.1:UnitAddCircle)-BaseSine.sine (q.1.1:UnitAddCircle))) := by
      funext z
      ring
    rw [he,add_comm] at hx'
    exact hx'
  · have hu' : HasFDerivAt (fun z : V => responseChoiceRho i*z.2.2+
          forceLift i (z.1.1,z.2.1))
          (responseChoiceRho i • responseCLM+(forceTheta i q • thetaCLM+forceFiber i q • fiberCLM)) q := hu
    rw [add_comm] at hu'
    exact hu'

theorem forceLift_lipschitz (i : SmoothResponseChoice) : ∃ K, LipschitzWith K (forceLift i) := by
  let phase (q : ℝ×ℝ) := (q.1:UnitAddCircle)
  let fiber (q : ℝ×ℝ) := (q.2:UnitAddCircle)
  have hp₀ : LipschitzWith 1 (@Prod.fst ℝ ℝ) := LipschitzWith.prod_fst
  have hf₀ : LipschitzWith 1 (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd
  have hp : LipschitzWith (1*1) phase := circle_quotient_lipschitz.comp hp₀
  have hf : LipschitzWith (1*1) fiber := circle_quotient_lipschitz.comp hf₀
  exact responseChoiceOn_lipschitz i hp hf

theorem force_coefficients_bounded (i : SmoothResponseChoice) :
    ∃ B : ℝ, 0≤B ∧ ∀ q : V, |phaseB q|≤B ∧ |forceTheta i q|≤B ∧ |forceFiber i q|≤B := by
  obtain ⟨K,hLift⟩ := forceLift_lipschitz i
  have hOp (q : V) : ‖forceDerivative i q‖≤(K:ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (x₀ := (q.1.1,q.2.1)) hLift
  refine ⟨2*Real.pi+(K:ℝ),by positivity,fun q => ⟨?_,?_,?_⟩⟩
  · unfold phaseB BaseSine.slope
    rw [BaseSine.cosine_coe,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (le_add_of_nonneg_right K.coe_nonneg)
  · have h := (forceDerivative i q).le_opNorm ((1,0):ℝ×ℝ)
    have hn : ‖((1,0):ℝ×ℝ)‖=1 := by norm_num [Prod.norm_def]
    rw [hn,mul_one,Real.norm_eq_abs] at h
    exact (h.trans (hOp q)).trans (le_add_of_nonneg_left (by positivity))
  · have h := (forceDerivative i q).le_opNorm ((0,1):ℝ×ℝ)
    have hn : ‖((0,1):ℝ×ℝ)‖=1 := by norm_num [Prod.norm_def]
    rw [hn,mul_one,Real.norm_eq_abs] at h
    exact (h.trans (hOp q)).trans (le_add_of_nonneg_left (by positivity))

#print axioms sectionLift_represents
#print axioms sectionLift_deriv
#print axioms force_coefficients_bounded

end
end AutonomousStrange.BaseProjective
