import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMeasurableLines

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

theorem positive_sequence_tendsto_zero_of_negative_log {f : ℕ→ℝ} (hp : ∀ n, 0<f n)
    {L : ℝ} (hL : L<0) (h : Tendsto (fun n : ℕ => Real.log (f n)/(n:ℝ)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hκ : L/2<0 := by linarith
  have hκ' : L<L/2 := by linarith
  have hExp : Tendsto (fun n : ℕ => Real.exp ((L/2)*(n:ℝ))) atTop (𝓝 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos (L/2)).le (Real.exp_lt_one_iff.mpr hκ)
    exact he.congr (fun n => by rw [mul_comm,Real.exp_nat_mul])
  apply squeeze_zero' (Eventually.of_forall fun n => (hp n).le) _ hExp
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually (gt_mem_nhds hκ')] with n hn hRate
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  exact (Real.log_le_iff_le_exp (hp n)).mp ((div_lt_iff₀ hN).mp hRate).le

theorem orbit_norm_tendsto_zero_of_negative_growth (p : Parameter) (θ : UnitAddCircle) {v : ℂ}
    (hv : v≠0) {L : ℝ} (hL : L<0) (h : growthLimit p θ v L) :
    Tendsto (fun n : ℕ => ‖planeOrbit p θ v n‖) atTop (𝓝 0) :=
  positive_sequence_tendsto_zero_of_negative_log
    (fun n => norm_pos_iff.mpr (planeOrbit_ne p θ hv n)) hL h

theorem planeOrbit_decay_shift (p : Parameter) (θ : UnitAddCircle) (v : ℂ)
    (h : Tendsto (fun n : ℕ => ‖planeOrbit p θ v n‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖planeOrbit p (θ+(p.1:UnitAddCircle)) (planeStep p θ v) n‖)
      atTop (𝓝 0) :=
  ((tendsto_add_atTop_iff_nat 1).mpr h).congr
    (fun n => congrArg norm (planeOrbit_shift_planeStep p θ v n).symm)

theorem planeBackOrbit_decay_shift (p : Parameter) (θ : UnitAddCircle) (v : ℂ)
    (h : Tendsto (fun n : ℕ => ‖planeBackOrbit p θ v n‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖planeBackOrbit p (θ+(p.1:UnitAddCircle)) (planeStep p θ v) n‖)
      atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp (h.congr
    (fun n => congrArg norm (planeBackOrbit_shift_planeStep p θ v n).symm))

/-- Two-sided scalar splitting data yield measurable covariant line fields
for the exact projective return. Neither measurability nor covariance of
the pointwise witnesses is assumed. The backward norm decay is required
on the expanding vector; the contracting forward exponent supplies
forward norm decay on the other vector. -/
theorem measurable_covariant_lines_of_two_sided_decay (p : Parameter)
    (hRates : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ (u s : ℂ) (Lu Ls : ℝ),
      wedge u s≠0 ∧ 0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls ∧
        Tendsto (fun n : ℕ => ‖planeBackOrbit p θ u n‖) atTop (𝓝 0)) :
    ∃ line stable : UnitAddCircle→UnitAddCircle, Measurable line ∧ Measurable stable ∧
      (∀ᵐ θ ∂(volume : Measure UnitAddCircle),
        line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2 ∧
        stable (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,stable θ)).2) ∧
      ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
        ∃ (u s : ℂ) (hu : u≠0) (hs : s≠0) (Lu Ls : ℝ),
          wedge u s≠0 ∧ circleLine u hu=line θ ∧ circleLine s hs=stable θ ∧
          0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls := by
  obtain ⟨line,hlm,hl⟩ := exists_measurable_decayingLine (planeBackOrbit p)
    (continuous_planeBackOrbit p) (wedge_backOrbit p)
  obtain ⟨stable,hsm,hs⟩ := exists_measurable_decayingLine (planeOrbit p)
    (continuous_planeOrbit p) (wedge_orbit p)
  refine ⟨line,stable,hlm,hsm,?_⟩
  have hGood : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      (line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2 ∧
        stable (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,stable θ)).2) ∧
      ∃ (u s : ℂ) (hu : u≠0) (hs : s≠0) (Lu Ls : ℝ),
        wedge u s≠0 ∧ circleLine u hu=line θ ∧ circleLine s hs=stable θ ∧
          0<Lu ∧ Ls<0 ∧ growthLimit p θ u Lu ∧ growthLimit p θ s Ls := by
    filter_upwards [hRates] with θ hθ
    obtain ⟨u,s,Lu,Ls,hW,hLu,hLs,huG,hsG,huBack⟩ := hθ
    have hu : u≠0 := by
      intro h
      exact hW (by simp [h,wedge])
    have hv : s≠0 := by
      intro h
      exact hW (by simp [h,wedge])
    have hvForward := orbit_norm_tendsto_zero_of_negative_growth p θ hv hLs hsG
    have hRepU : line θ=circleLine u hu :=
      hl θ _ (decayingLine_of_vector _ (planeBackOrbit_real_mul p) θ hu rfl huBack)
    have hRepS : stable θ=circleLine s hv :=
      hs θ _ (decayingLine_of_vector _ (planeOrbit_real_smul p) θ hv rfl hvForward)
    refine ⟨⟨?_,?_⟩,⟨u,s,hu,hv,Lu,Ls,hW,hRepU.symm,hRepS.symm,hLu,hLs,huG,hsG⟩⟩
    · rw [hRepU,← circleLine_step]
      apply hl
      exact decayingLine_of_vector _ (planeBackOrbit_real_mul p) _ (planeStep_ne p θ hu) rfl
        (planeBackOrbit_decay_shift p θ u huBack)
    · rw [hRepS,← circleLine_step]
      apply hs
      exact decayingLine_of_vector _ (planeOrbit_real_smul p) _ (planeStep_ne p θ hv) rfl
        (planeOrbit_decay_shift p θ s hvForward)
  exact ⟨hGood.mono (fun _ h => h.1),hGood.mono (fun _ h => h.2)⟩

#print axioms measurable_covariant_lines_of_two_sided_decay

end
end AutonomousStrange.BaseProjective
