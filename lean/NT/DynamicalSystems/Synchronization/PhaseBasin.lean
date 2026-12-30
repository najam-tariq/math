import NT.DynamicalSystems.Synchronization.History
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace Mirollo

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem period_pos : 0 < naturalPeriod := Real.log_pos (by norm_num [α])

theorem continuous_rise : Continuous rise := by
  unfold rise drift
  fun_prop

theorem rise_derivative (x : ℝ) :
    HasDerivAt rise (inputI*naturalPeriod*Real.exp (-(naturalPeriod*x))) x := by
  have he := ((((hasDerivAt_id x).const_mul naturalPeriod).neg).exp)
  have h := (hasDerivAt_const x inputI).sub (he.const_mul inputI)
  convert h using 1
  · funext z
    simp [rise,drift,Pi.sub_apply,Pi.neg_apply]
  · simp only [id_eq,Pi.neg_apply,mul_one]
    ring

theorem rise_strictConcave : StrictConcaveOn ℝ (Icc 0 1) rise := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) continuous_rise.continuousOn
  intro x _
  have hfun : deriv rise=(fun z => inputI*naturalPeriod*Real.exp (-(naturalPeriod*z))) :=
    funext fun z => (rise_derivative z).deriv
  change deriv (deriv rise) x<0
  rw [hfun]
  have he := ((((hasDerivAt_id x).const_mul naturalPeriod).neg).exp).const_mul (inputI*naturalPeriod)
  have he' : HasDerivAt (fun y => inputI*naturalPeriod*Real.exp (-(naturalPeriod*y)))
      (inputI*naturalPeriod*(Real.exp (-(naturalPeriod*x))*(-naturalPeriod))) x := by
    simpa only [Pi.neg_apply,id_eq,mul_one] using he
  rw [he'.deriv]
  have hI : 0 < inputI := by norm_num [inputI]
  exact mul_neg_of_pos_of_neg (mul_pos hI period_pos)
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos period_pos))

def phaseCube : Set Voltages := {φ | ∀ i : V, 0 < φ i ∧ φ i < 1}
def phaseTimers (φ : Voltages) : Voltages := fun i => timer 1 (rise (φ i))
def basin : Set Voltages := {φ | φ∈phaseCube ∧ timerBox (phaseTimers φ)}

theorem phaseCube_open : IsOpen phaseCube := by
  have he : phaseCube=⋂ i : V,{φ : Voltages | 0 < φ i ∧ φ i < 1} := by
    ext φ; simp [phaseCube]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

theorem timerBox_open : IsOpen {x : Voltages | timerBox x} := by
  have he : {x : Voltages | timerBox x}=
      ⋂ i : V,{x : Voltages | |x i-timerCenter i| < (1:ℝ)/100000} := by
    ext t; simp [timerBox]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

theorem phaseTimers_cont : Continuous phaseTimers := by
  apply continuous_pi
  intro i
  unfold phaseTimers timer
  have h : Continuous (fun φ : Voltages => rise (φ i)) := continuous_rise.comp (continuous_apply i)
  fun_prop

theorem basin_open : IsOpen basin :=
  phaseCube_open.inter (timerBox_open.preimage phaseTimers_cont)

private theorem voltageCenter_valid (i : V) : 0 < voltage 1 (timerCenter i) ∧ voltage 1 (timerCenter i) < 1 := by
  have h := box_valid timerCenter box_nonempty i
  unfold voltage α inputI at *
  norm_num at h ⊢
  exact ⟨by linarith only [h.2],by linarith only [h.1]⟩

private theorem phase_exists {x : ℝ} (h : 0 < x ∧ x < 1) :
    ∃ a : ℝ, (0 < a ∧ a < 1) ∧ rise a=x := by
  have he : x∈Icc (rise 0) (rise 1) := by
    simpa only [rise_zero,rise_one] using (show x∈Icc (0:ℝ) 1 from ⟨h.1.le,h.2.le⟩)
  obtain ⟨a,ha,ha'⟩ := (intermediate_value_Icc (by norm_num) continuous_rise.continuousOn) he
  refine ⟨a,⟨?_,?_⟩,ha'⟩
  · refine lt_of_le_of_ne ha.1 ?_
    intro he
    rw [←he,rise_zero] at ha'
    exact h.1.ne' ha'.symm
  · refine lt_of_le_of_ne ha.2 ?_
    intro he
    rw [he,rise_one] at ha'
    exact h.2.ne' ha'

theorem basin_nonempty : basin.Nonempty := by
  have he (i : V) := phase_exists (voltageCenter_valid i)
  choose φ hφ hval using he
  refine ⟨φ,show φ∈phaseCube ∧ timerBox (phaseTimers φ) from ⟨hφ,?_⟩⟩
  have ht : phaseTimers φ=timerCenter := by
    funext i
    simp only [phaseTimers,hval,voltage_inverse (by norm_num : (0:ℝ)<1)]
  rw [ht]
  exact box_nonempty

theorem basin_positive : 0 < volume basin := basin_open.measure_pos _ basin_nonempty

/-- Positive-measure initial conditions in the identical leaky model
never have a global event under the immediate complete-reset cascade. -/
theorem original_rule_counterexample :
    graph.Connected ∧ StrictMono rise ∧ StrictConcaveOn ℝ (Icc 0 1) rise ∧
    IsOpen basin ∧ 0 < volume basin ∧
    (∀ φ∈basin, φ∈phaseCube ∧ ¬EventualUnison 1 (phaseTimers φ)) := by
  exact ⟨graph_connected,rise_strictMono,rise_strictConcave,basin_open,basin_positive,
    fun φ h => ⟨h.1,box_never_unison h.2⟩⟩

/-- The original almost-all quantifier is false for this connected
system under the allowed immediate complete-reset convention. -/
theorem not_almost_all_unison :
    ¬ (∀ᵐ φ ∂volume.restrict phaseCube, EventualUnison 1 (phaseTimers φ)) := by
  intro h
  rw [ae_restrict_iff' phaseCube_open.measurableSet] at h
  have hz : ∀ᵐ φ ∂(volume : Measure Voltages), φ∉basin :=
    h.mono (fun φ hf hb => (box_never_unison hb.2) (hf hb.1))
  rw [ae_iff] at hz
  have hzero : volume basin=0 := by simpa using hz
  exact (ne_of_gt basin_positive) hzero

#print axioms not_almost_all_unison
#print axioms original_rule_counterexample

end
end Mirollo
