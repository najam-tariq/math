import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveDirectionalSeparation

namespace AutonomousStrange.BaseProjective

open Function Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable (p : Parameter)

theorem backOrbit_norm_tendsto_zero_of_negative_growth (θ : UnitAddCircle) {v : ℂ} (hv : v≠0)
    {L : ℝ} (hL : L<0)
    (h : Tendsto (fun n : ℕ => Real.log ‖planeBackOrbit p θ v n‖/(n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => ‖planeBackOrbit p θ v n‖) atTop (𝓝 0) :=
  positive_sequence_tendsto_zero_of_negative_log
    (fun n => norm_pos_iff.mpr (planeBackOrbit_ne p θ hv n)) hL h

/-- Positive limits of the forward and backward operator norms supply
the full two-sided vector data for the exact projective cocycle. The
separation of the directions is derived rather than assumed, and the
forward growth of the backward-contracting line is the top exponent. -/
theorem two_sided_vector_decay_ae_of_operator_limits {Lf Lb : ℝ}
    (hLf : 0<Lf) (hLb : 0<Lb)
    (hF : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      Tendsto (fun n : ℕ => Real.log ‖planeOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 Lf))
    (hB : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      Tendsto (fun n : ℕ => Real.log ‖planeBackOrbitCLM p θ n‖/(n:ℝ)) atTop (𝓝 Lb)) :
    ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ u s : ℂ,
      wedge u s≠0 ∧ growthLimit p θ u Lf ∧ growthLimit p θ s (-Lf) ∧
        Tendsto (fun n : ℕ => Real.log ‖planeBackOrbit p θ u n‖/(n:ℝ)) atTop (𝓝 (-Lb)) ∧
        Tendsto (fun n : ℕ => ‖planeBackOrbit p θ u n‖) atTop (𝓝 0) := by
  obtain ⟨stable,hsm,hs⟩ := exists_measurable_decayingLine (planeOrbit p)
    (continuous_planeOrbit p) (wedge_orbit p)
  obtain ⟨unstable,_,hu⟩ := exists_measurable_decayingLine (planeBackOrbit p)
    (continuous_planeBackOrbit p) (wedge_backOrbit p)
  have hS : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      DecayingLine (planeOrbit p) θ (stable θ) ∧
      stable (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,stable θ)).2 ∧
      ∃ s : ℂ, ∃ hs : s≠0, circleLine s hs=stable θ ∧ growthLimit p θ s (-Lf) := by
    filter_upwards [hF] with θ hθ
    obtain ⟨s,hNorm,hGrow⟩ := exists_forward_contracting_of_positive_operator_exponent p θ hLf hθ
    have hsn : s≠0 := norm_ne_zero_iff.mp (hNorm.trans_ne one_ne_zero)
    have hD := orbit_norm_tendsto_zero_of_negative_growth p θ hsn (neg_lt_zero.mpr hLf) hGrow
    have hLine : DecayingLine (planeOrbit p) θ (circleLine s hsn) :=
      decayingLine_of_vector _ (planeOrbit_real_smul p) θ hsn rfl hD
    have he := hs θ _ hLine
    refine ⟨by rwa [he],?_,⟨s,hsn,he.symm,hGrow⟩⟩
    rw [he,← circleLine_step]
    apply hs
    exact decayingLine_of_vector _ (planeOrbit_real_smul p) _ (planeStep_ne p θ hsn) rfl
      (planeOrbit_decay_shift p θ s hD)
  have hU : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      DecayingLine (planeBackOrbit p) θ (unstable θ) ∧
      ∃ u : ℂ, ∃ hu : u≠0, circleLine u hu=unstable θ ∧
        Tendsto (fun n : ℕ => Real.log ‖planeBackOrbit p θ u n‖/(n:ℝ)) atTop (𝓝 (-Lb)) ∧
        Tendsto (fun n : ℕ => ‖planeBackOrbit p θ u n‖) atTop (𝓝 0) := by
    filter_upwards [hB] with θ hθ
    obtain ⟨u,hNorm,hGrow⟩ := exists_backward_contracting_of_positive_operator_exponent p θ hLb hθ
    have hun : u≠0 := norm_ne_zero_iff.mp (hNorm.trans_ne one_ne_zero)
    have hD := backOrbit_norm_tendsto_zero_of_negative_growth p θ hun (neg_lt_zero.mpr hLb) hGrow
    have hLine : DecayingLine (planeBackOrbit p) θ (circleLine u hun) :=
      decayingLine_of_vector _ (planeBackOrbit_real_mul p) θ hun rfl hD
    have he := hu θ _ hLine
    exact ⟨by rwa [he],u,hun,he.symm,hGrow,hD⟩
  have hDist := ae_contracting_lines_distinct p stable unstable hsm
    (hS.mono fun _ h => h.2.1) (hS.mono fun _ h => h.1) (hU.mono fun _ h => h.1)
  filter_upwards [hF,hS,hU,hDist] with θ hθ hsθ huθ hd
  obtain ⟨s,hsn,hsLine,hsGrow⟩ := hsθ.2.2
  obtain ⟨u,hun,huLine,huBack,huDecay⟩ := huθ.2
  have hw : wedge u s≠0 :=
    fun h => hd (huLine.symm.trans ((wedge_zero_same_line hun hsn h).trans hsLine))
  exact ⟨u,s,hw,growthLimit_of_independent_forward_contracting p θ hw hθ hsGrow,
    hsGrow,huBack,huDecay⟩

#print axioms two_sided_vector_decay_ae_of_operator_limits

end
end AutonomousStrange.BaseProjective
