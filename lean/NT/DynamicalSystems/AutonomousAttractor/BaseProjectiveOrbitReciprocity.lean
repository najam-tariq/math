import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveOperatorGrowth
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable (p : Parameter)

theorem phaseOrbit_succ_add (θ : UnitAddCircle) (n : ℕ) :
    phaseOrbit p θ (n+1)=phaseOrbit p θ n+(p.1:UnitAddCircle) := by
  unfold phaseOrbit
  rw [succ_nsmul,add_assoc]

/-- The backward product at the terminal phase is the exact inverse
of the forward product at its starting phase. -/
theorem planeBackOrbit_cancel_forward (θ : UnitAddCircle) (v : ℂ) (n : ℕ) :
    planeBackOrbit p (phaseOrbit p θ n) (planeOrbit p θ v n) n=v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [phaseOrbit_succ_add,planeOrbit,planeBackOrbit_shift_planeStep,ih]

/-- In dimension two, an area-preserving map and its inverse have
the same operator norm. Here the inverse is the actual backward product
based at the terminal phase. -/
theorem terminal_backward_norm_eq_forward (θ : UnitAddCircle) (n : ℕ) :
    ‖planeBackOrbitCLM p (phaseOrbit p θ n) n‖=‖planeOrbitCLM p θ n‖ := by
  let A := planeOrbitCLM p θ n
  let B := planeBackOrbitCLM p (phaseOrbit p θ n) n
  have hA (v w : ℂ) : wedge (A v) (A w)=wedge v w := by
    simpa only [A,planeOrbitCLM_apply] using wedge_orbit p θ v w n
  have hB (v w : ℂ) : wedge (B v) (B w)=wedge v w := by
    simpa only [B,planeBackOrbitCLM_apply] using wedge_backOrbit p (phaseOrbit p θ n) v w n
  have he (v : ℂ) : B (A v)=v := by
    simpa only [A,B,planeOrbitCLM_apply,planeBackOrbitCLM_apply] using
      planeBackOrbit_cancel_forward p θ v n
  change ‖B‖=‖A‖
  refine le_antisymm (B.opNorm_le_bound (norm_nonneg _) ?_)
    (A.opNorm_le_bound (norm_nonneg _) ?_)
  · intro w
    obtain ⟨v,rfl⟩ := plane_area_surjective A hA w
    rw [he]
    exact plane_area_norm_lower A hA v
  · intro v
    simpa only [he] using plane_area_norm_lower B hB (A v)

def basePhaseShift (θ : UnitAddCircle) : UnitAddCircle := θ+(p.1:UnitAddCircle)

theorem basePhaseShift_iterate (θ : UnitAddCircle) (n : ℕ) :
    ((basePhaseShift p)^[n]) θ=phaseOrbit p θ n := by
  induction n with
  | zero => simp [phaseOrbit]
  | succ n ih =>
    rw [iterate_succ_apply',ih,phaseOrbit_succ_add]
    rfl

theorem basePhaseShift_measurePreserving :
    MeasurePreserving (basePhaseShift p) (volume : Measure UnitAddCircle) volume :=
  measurePreserving_add_right volume _

theorem phaseOrbit_measurePreserving (n : ℕ) :
    MeasurePreserving (fun θ => phaseOrbit p θ n) (volume : Measure UnitAddCircle) volume := by
  have he : (fun θ => phaseOrbit p θ n)=(basePhaseShift p)^[n] :=
    funext fun θ => (basePhaseShift_iterate p θ n).symm
  rw [he]
  exact (basePhaseShift_measurePreserving p).iterate n

/-- An almost-everywhere covariance identity holds simultaneously at
every nonnegative return on one conull subset of base phases. -/
theorem ae_covariant_line_forward_iterates (s : UnitAddCircle→UnitAddCircle)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      s (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,s θ)).2) :
    ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∀ n : ℕ,
      circleLine (planeOrbit p θ (representativeVector (s θ)) n)
        (planeOrbit_ne p θ (representativeVector_ne (s θ)) n)=s (phaseOrbit p θ n) := by
  have hAll (n : ℕ) : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      s (phaseOrbit p θ n+(p.1:UnitAddCircle))=
        (baseReturn p (phaseOrbit p θ n,s (phaseOrbit p θ n))).2 :=
    (phaseOrbit_measurePreserving p n).quasiMeasurePreserving.ae
      (p := fun θ => s (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,s θ)).2) hCov
  filter_upwards [ae_all_iff.2 hAll] with θ hθ n
  have hGraph (k : ℕ) : ((baseReturn p)^[k]) (θ,s θ)=(phaseOrbit p θ k,s (phaseOrbit p θ k)) := by
    induction k with
    | zero => simp [phaseOrbit]
    | succ k ih =>
      rw [iterate_succ_apply',ih,phaseOrbit_succ_add]
      exact Prod.ext (baseReturn_phase p (phaseOrbit p θ k,s (phaseOrbit p θ k))) (hθ k).symm
  have h := baseReturn_planeOrbit p θ (representativeVector (s θ)) (representativeVector_ne (s θ)) n
  rw [representativeVector_line,hGraph] at h
  exact (congrArg Prod.snd h).symm

theorem representativeVector_norm (s : UnitAddCircle) :
    ‖representativeVector s‖=1 := by
  change ‖(Circle.exp (Real.pi*representativeAngle s):ℂ)‖=1
  exact Circle.norm_coe _

/-- Along a covariant line the forward norm at the starting phase and
the backward norm at the terminal phase are exact reciprocals, with
no sign convention on the unit representatives. -/
theorem ae_covariant_norm_reciprocal (s : UnitAddCircle→UnitAddCircle)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      s (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,s θ)).2) :
    ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∀ n : ℕ,
      ‖planeOrbit p θ (representativeVector (s θ)) n‖ *
        ‖planeBackOrbit p (phaseOrbit p θ n) (representativeVector (s (phaseOrbit p θ n))) n‖=1 := by
  filter_upwards [ae_covariant_line_forward_iterates p s hCov] with θ hθ n
  let v := representativeVector (s θ)
  let w := planeOrbit p θ v n
  let q := phaseOrbit p θ n
  have hw : w≠0 := planeOrbit_ne p θ (representativeVector_ne (s θ)) n
  obtain ⟨c,hc⟩ := exists_real_mul_representative hw (s q) (hθ n)
  have hNorm := congrArg norm hc
  rw [representativeVector_norm,norm_mul] at hNorm
  change ‖w‖*‖planeBackOrbit p q (representativeVector (s q)) n‖=1
  rw [hc,planeBackOrbit_real_mul]
  have he : planeBackOrbit p q w n=v := planeBackOrbit_cancel_forward p θ v n
  rw [he,norm_mul,show ‖v‖=1 from representativeVector_norm _,mul_one,mul_comm]
  exact hNorm.symm

#print axioms planeBackOrbit_cancel_forward
#print axioms terminal_backward_norm_eq_forward
#print axioms ae_covariant_norm_reciprocal

end
end AutonomousStrange.BaseProjective
