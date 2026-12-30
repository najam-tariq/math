import Mathlib

namespace AutonomousStrange

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

private theorem circle_continuous_approx {f : UnitAddCircle → ℂ} (hf : Integrable f)
    {r : ℝ} (hr : 0<r) :
    ∃ g : C(UnitAddCircle,ℂ), (∫ x, ‖f x-g x‖)<r := by
  let T := (ContinuousMap.toLp 1 volume ℝ :
    C(UnitAddCircle,ℂ) →L[ℝ] Lp ℂ 1 volume)
  have hd : DenseRange T := ContinuousMap.toLp_denseRange ℂ volume (p := 1) ℝ ENNReal.one_ne_top
  obtain ⟨g,hg⟩ := Metric.denseRange_iff.mp hd (hf.toL1 f) r hr
  refine ⟨g,?_⟩
  have h : ‖hf.toL1 f - T g‖ = ∫ x, ‖f x - g x‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hf.toL1 f) (T g), hf.coeFn_toL1,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) volume g] with x h₁ h₂ h₃
    change (T g) x = g x at h₃
    simp only [h₁,Pi.sub_apply,h₂,h₃]
  rw [dist_eq_norm,h] at hg
  exact hg

private theorem circle_continuous_translate_small (g : C(UnitAddCircle,ℂ)) {r : ℝ}
    (hr : 0<r) :
    ∀ᶠ s : UnitAddCircle in 𝓝 0, (∫ x, ‖g (x+s)-g x‖)≤r := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous) r hr
  filter_upwards [Metric.ball_mem_nhds (0:UnitAddCircle) hδ] with s hs
  have hh (x : UnitAddCircle) : ‖g (x+s)-g x‖ ≤ r := by
    have he : dist (x+s) x < δ := by
      change dist s 0 < δ at hs
      simpa using (show dist (x+s) (x+0) < δ by
        rw [dist_add_left]; exact hs)
    simpa only [dist_eq_norm] using (hu he).le
  calc
    _ ≤ ∫ _ : UnitAddCircle, r := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _) (Eventually.of_forall hh)
    _ = _ := by simp [measureReal_def,AddCircle.measure_univ]

private theorem circle_translate_triangle {f g : UnitAddCircle→ℂ}
    (hf : Integrable f) (hg : Integrable g) (s : UnitAddCircle) :
    (∫ x, ‖f (x+s)-f x‖) ≤
      (∫ x, ‖f x-g x‖)+(∫ x, ‖g (x+s)-g x‖)+(∫ x, ‖f x-g x‖) := by
  let A (x : UnitAddCircle) := ‖f (x+s)-g (x+s)‖
  let B (x : UnitAddCircle) := ‖g (x+s)-g x‖
  let C (x : UnitAddCircle) := ‖g x-f x‖
  have hmp := measurePreserving_add_right (volume : Measure UnitAddCircle) s
  have hfS : Integrable (fun x => f (x+s)) := hmp.integrable_comp_of_integrable hf
  have hgS : Integrable (fun x => g (x+s)) := hmp.integrable_comp_of_integrable hg
  have hA : Integrable A := (hfS.sub hgS).norm
  have hB : Integrable B := (hgS.sub hg).norm
  have hC : Integrable C := (hg.sub hf).norm
  have hI : Integrable (fun x => ‖f (x+s)-f x‖) := (hfS.sub hf).norm
  have he₁ : (∫ x, A x) = ∫ x, ‖f x-g x‖ :=
    integral_add_right_eq_self (fun x => ‖f x-g x‖) s
  have he₂ : (∫ x, C x) = ∫ x, ‖f x-g x‖ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => norm_sub_rev _ _
  calc
    _ ≤ ∫ x, A x+B x+C x := by
      apply integral_mono hI ((hA.add hB).add hC)
      intro x
      change ‖f (x+s)-f x‖ ≤ A x+B x+C x
      have he : f (x+s)-f x = (f (x+s)-g (x+s))+(g (x+s)-g x)+(g x-f x) := by abel
      exact (congrArg norm he).le.trans ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl))
    _ = ((∫ x, A x+B x) + ∫ x, C x) := integral_add (hA.add hB) hC
    _ = ((∫ x, A x)+(∫ x, B x)) + ∫ x, C x :=
      congrArg (· + (∫ x, C x)) (integral_add hA hB)
    _ = _ := congrArg₂ (fun a c => a+(∫ x, B x)+c) he₁ he₂

/-- Translations tending to zero on the circle also tend to the identity
in L¹ for every integrable function. This covers measurable unit phases,
without assuming the cocycle solution is continuous. -/
theorem circle_translation_L1 {f : UnitAddCircle→ℂ} (hf : Integrable f) :
    Tendsto (fun s : UnitAddCircle => ∫ x, ‖f (x+s)-f x‖) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg⟩ := circle_continuous_approx hf (show 0<ε/4 by positivity)
  have hgInt : Integrable (g : UnitAddCircle→ℂ) := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  filter_upwards [circle_continuous_translate_small g (show 0<ε/4 by positivity)] with s hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ _ := circle_translate_triangle hf hgInt s
    _ ≤ ε/4+ε/4+ε/4 := add_le_add (add_le_add hg.le hs) hg.le
    _ < _ := by linarith

#print axioms circle_translation_L1

end
end AutonomousStrange
