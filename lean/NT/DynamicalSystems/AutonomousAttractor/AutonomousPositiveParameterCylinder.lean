import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveParameterPackage
import NT.DynamicalSystems.AutonomousAttractor.ResponsePassageClock

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- A single bound on the fixed section pulse and a single nonempty
amplitude interval work for every parameter of the selected family. -/
theorem uniform_roof_amplitude_interval {q : ℕ→ℕ} (hq : StrictMono q) :
    ∃ B ε : ℝ, 0≤B ∧ 0<ε ∧ (∀ s, sectionPulse s≤B) ∧
      ∀ c∈Ioo (0:ℝ) ε, ∀ x, |cosineRoof q c x-1|≤(2*(B+1))⁻¹ := by
  obtain ⟨B,hB,hPulse⟩ := sectionPulse_bounded
  let W := ∑' n, clockWeight q n
  let D := (2*(B+1))⁻¹
  have hW : 0≤W := tsum_nonneg fun n => (weight_pos q n).le
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨B,D/(W+1),hB,by positivity,hPulse,?_⟩
  intro c hc x
  calc
    _ ≤ |c| *W := cosineRoof_abs_sub_one hq c x
    _ ≤ (D/(W+1))*W := by
      rw [abs_of_pos hc.1]
      exact mul_le_mul_of_nonneg_right hc.2.le hW
    _ ≤ (D/(W+1))*(W+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = D := div_mul_cancel₀ _ (by positivity)

/-- The sourced twist slice assertion gives a positive-volume set in
all four real parameters with one fixed response law, extra rotation
and roof sequence. The retained roof condition holds on a common open
interval in the fourth parameter. -/
theorem positive_four_parameter_cylinder_of_twist_input (initial : ℕ)
    (hTwist : ∀ σ : ℝ, 0<σ → ∃ A : ℝ, 1<A ∧ TwistSliceInput σ A) :
    ∃ (i : SmoothResponseChoice) (d : ClockDenominators), d.q 0=initial+2 ∧ Irrational d.beta ∧
      ∃ σ A B ε : ℝ, 0<σ ∧ 1<A ∧ 0≤B ∧ 0<ε ∧ (∀ s, sectionPulse s≤B) ∧
        (∀ c∈Ioo (0:ℝ) ε, ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹) ∧
        ∃ R : Set RealParameter, R⊆admissibleRealParameters σ A ∧ MeasurableSet R ∧
          MeasurableSet (R ×ˢ Ioo (0:ℝ) ε) ∧
          0<(volume : Measure (RealParameter×ℝ)) (R ×ˢ Ioo (0:ℝ) ε) ∧
          ∀ z∈R, ∀ c∈Ioo (0:ℝ) ε, let p := realParameter z
            p∈admissibleProjectiveParameters σ ∧ (∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹) ∧
            (∀ x, ¬ LipschitzNear
              (responseGraph (baseReturn p) (responseChoiceRho i)
                (responseChoiceOn i Prod.fst Prod.snd)) x) ∧
            (∀ x, DenseRange (fun n : ℕ =>
              (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle))^[n] x)) ∧
            DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))) := by
  obtain ⟨i,d,hInit,hBeta,σ,A,hσ,hA,R,hSub,hR,hRPos,hData⟩ :=
    fixed_response_clock_positive_real_region_of_twist_input initial hTwist
  obtain ⟨B,ε,hB,hε,hPulse,hRoof⟩ := uniform_roof_amplitude_interval d.strict
  refine ⟨i,d,hInit,hBeta,σ,A,B,ε,hσ,hA,hB,hε,hPulse,hRoof,R,hSub,hR,
    hR.prod measurableSet_Ioo,?_,?_⟩
  · change 0<((volume : Measure RealParameter).prod (volume : Measure ℝ)) (R ×ˢ Ioo 0 ε)
    rw [Measure.prod_prod,Real.volume_Ioo,sub_zero]
    exact ENNReal.mul_pos hRPos.ne' (ENNReal.ofReal_pos.2 hε).ne'
  · intro z hz c hc
    exact ⟨(hSub hz).2,hRoof c hc,hData z hz⟩

#print axioms positive_four_parameter_cylinder_of_twist_input

end
end AutonomousStrange.BaseProjective
