import NT.DynamicalSystems.AutonomousAttractor.ResponseSectionDerivative
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFiberRates

namespace AutonomousStrange.BaseProjective

open Function Filter Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

def sectionOrbit (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) : ℕ→V
  | 0 => q
  | n+1 => sectionLift p β i (sectionOrbit p β i q n) (sectionOrbit p β i q n)

theorem sectionOrbit_projects (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    reduceSection (sectionOrbit p β i q n)=((sectionReturn p β i)^[n]) (reduceSection q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sectionOrbit,iterate_succ_apply',← ih]
    exact (sectionLift_represents p β i (sectionOrbit p β i q n)).self_of_nhds

def readBase (q : SectionState) : Torus := (q.1.1,q.2.1)

theorem readBase_semiconj (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) :
    Semiconj readBase (sectionReturn p β i) (baseReturn p : Torus→Torus) := by
  intro q
  rfl

theorem readBase_sectionOrbit (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    readBase (reduceSection (sectionOrbit p β i q n)) =
      ((baseReturn p)^[n]) ((q.1.1:UnitAddCircle),(q.2.1:UnitAddCircle)) := by
  rw [sectionOrbit_projects]
  exact ((readBase_semiconj p β i).iterate_right n) (reduceSection q)

theorem sectionOrbit_phase (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    ((sectionOrbit p β i q n).1.1:UnitAddCircle) = phaseOrbit p (q.1.1:UnitAddCircle) n := by
  have h := congrArg Prod.fst (readBase_sectionOrbit p β i q n)
  rw [baseReturn_first_iterate] at h
  exact h

theorem sectionOrbit_fiber (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    iterFiber p (q.1.1:UnitAddCircle) n (q.2.1:UnitAddCircle) =
      ((sectionOrbit p β i q n).2.1:UnitAddCircle) :=
  (congrArg Prod.snd (readBase_sectionOrbit p β i q n)).symm

def sectionIterLift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) : ℕ→V→V
  | 0 => id
  | n+1 => sectionLift p β i (sectionOrbit p β i q n) ∘ sectionIterLift p β i q n

def sectionIterDeriv (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    V→L[ℝ] V :=
  let qn := sectionOrbit p β i q
  iterate (responseChoiceRho i) (fun j => fiberB p (qn j)) (fun j => phaseB (qn j))
    (fun j => forceTheta i (qn j)) (fun j => forceFiber i (qn j)) n

theorem sectionIterLift_value (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    sectionIterLift p β i q n q=sectionOrbit p β i q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sectionIterLift,comp_apply,ih,sectionOrbit]

theorem sectionIterLift_deriv (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    HasFDerivAt (sectionIterLift p β i q n) (sectionIterDeriv p β i q n) q := by
  induction n with
  | zero => exact hasFDerivAt_id q
  | succ n ih =>
    have hd := sectionLift_deriv p β i (sectionOrbit p β i q n)
    rw [← sectionIterLift_value p β i q n] at hd
    have hc := hd.comp q ih
    rw [sectionIterLift_value] at hc
    exact hc

theorem sectionIterLift_represents (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    ∀ᶠ v : V in 𝓝 q, reduceSection (sectionIterLift p β i q n v) =
      ((sectionReturn p β i)^[n]) (reduceSection v) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
    have hc := (sectionIterLift_deriv p β i q n).continuousAt.tendsto
    rw [sectionIterLift_value] at hc
    filter_upwards [ih,hc.eventually (sectionLift_represents p β i (sectionOrbit p β i q n))]
      with v hv he
    rw [sectionIterLift,comp_apply,he,hv,iterate_succ_apply']

theorem section_prefix_succ (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) (n : ℕ) :
    fiberJacobian p (q.1.1:UnitAddCircle) (n+1) q.2.1 =
      fiberB p (sectionOrbit p β i q n)*fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1 := by
  rw [fiberB,sectionOrbit_phase]
  exact fiberJacobian_mul p (q.1.1:UnitAddCircle) n 1 q.2.1 (sectionOrbit p β i q n).2.1
    (sectionOrbit_fiber p β i q n)

theorem fiber_prefix_zero (p : Parameter) (θ : UnitAddCircle) (x : ℝ) :
    fiberJacobian p θ 0 x=1 := by
  simp only [fiberJacobian,orbitCurve,planeOrbit,unitVector,Circle.norm_coe,one_pow,inv_one]

theorem section_prefix_ratios (p : Parameter) (q : V) {rate ε : ℝ}
    (hRate : rate≤0) (hε : 0<ε)
    (hFiber : Tendsto (fun n : ℕ => Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ))
      atTop (𝓝 rate)) :
    ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, i≤j → j≤N →
      fiberJacobian p (q.1.1:UnitAddCircle) j q.2.1 /
        fiberJacobian p (q.1.1:UnitAddCircle) i q.2.1 ≤ Real.exp (ε*(N:ℝ)) := by
  refine (eventually_log_segments_le hRate hFiber hε).mono fun N h i j hij hjN => ?_
  have hpos : 0 < fiberJacobian p (q.1.1:UnitAddCircle) j q.2.1 /
      fiberJacobian p (q.1.1:UnitAddCircle) i q.2.1 :=
    div_pos (fiberJacobian_pos p _ _ _) (fiberJacobian_pos p _ _ _)
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (fiberJacobian_pos p _ _ _).ne' (fiberJacobian_pos p _ _ _).ne']
  exact h i j hij hjN

/-- Zero logarithmic growth of the actual return derivative in the section
charts, whenever the base fiber exponent is nonpositive. -/
theorem section_log_rate_zero (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V)
    {rate : ℝ} (hRate : rate≤0)
    (hFiber : Tendsto (fun n : ℕ => Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ))
      atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => Real.log ‖sectionIterDeriv p β i q n‖/(n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hCoeff⟩ := force_coefficients_bounded i
  have hρ : |responseChoiceRho i|≤1 := by
    rw [abs_of_pos (responseChoiceRho_pos i)]
    exact (responseChoiceRho_lt_one i).le
  exact tendsto_triangular_log_rate _ _ _ _ _ (fun n => fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)
    hρ (fun n => fiberJacobian_pos p _ n _) (fiber_prefix_zero p _ _)
    (section_prefix_succ p β i q) hB
    (fun n => (hCoeff _).1) (fun n => (hCoeff _).2.1) (fun n => (hCoeff _).2.2)
    (fun ε hε => section_prefix_ratios p q hRate hε hFiber)

/-- The exponent of the full section derivative is zero for almost every
phase and real fiber angle, uniformly over the other phase and response
coordinate, given the manuscript's almost-everywhere plane splitting. -/
theorem section_log_rate_ae_zero_of_split (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {L : ℝ} (hL : 0<L)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ u s Ls, u≠0 ∧ s≠0 ∧
      wedge u s≠0 ∧ Ls<0 ∧ growthLimit p θ u L ∧ growthLimit p θ s Ls) :
    ∀ᵐ z ∂(volume : Measure UnitAddCircle).prod (volume : Measure ℝ),
      ∀ q : V, (q.1.1:UnitAddCircle)=z.1 → q.2.1=z.2 →
        Tendsto (fun n : ℕ => Real.log ‖sectionIterDeriv p β i q n‖/(n:ℝ)) atTop (𝓝 0) := by
  filter_upwards [fiber_exponent_ae_prod p hL hSplit] with z hz q hθ hx
  apply section_log_rate_zero p β i q (show -2*L≤0 by linarith only [hL])
  simpa only [hθ,hx] using hz

#print axioms sectionIterLift_deriv
#print axioms sectionIterLift_represents
#print axioms section_prefix_succ
#print axioms section_log_rate_zero
#print axioms section_log_rate_ae_zero_of_split

end
end AutonomousStrange.BaseProjective
