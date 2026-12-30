import NT.DynamicalSystems.BasinCrisis.FourierContour
import NT.DynamicalSystems.BasinCrisis.FourierParameter

namespace BasinCrisis

open Set Function MeasureTheory

noncomputable section

private theorem stripFourierCoeff_zero_sub {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (fourierStrip R)) (hg : DifferentiableOn ℂ g (fourierStrip R))
    (k : ℤ) :
    stripFourierCoeff (fun z => f z - g z) k 0 =
      stripFourierCoeff f k 0 - stripFourierCoeff g k 0 := by
  have hmaps : MapsTo (Complex.ofReal : ℝ → ℂ) univ (fourierStrip R) := by
    intro x _
    change |(x : ℂ).im| < R
    simpa using hR
  have hfc := continuousOn_univ.1
    (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps)
  have hgc := continuousOn_univ.1
    (hg.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps)
  have hmode : Continuous (fun x : ℝ => fourierMode (-k) (x : ℂ)) := by
    unfold fourierMode
    fun_prop
  have hIf : IntervalIntegrable (fun x : ℝ => f (x : ℂ) * fourierMode (-k) (x : ℂ)) volume 0 1 :=
    (hfc.mul hmode).intervalIntegrable 0 1
  have hIg : IntervalIntegrable (fun x : ℝ => g (x : ℂ) * fourierMode (-k) (x : ℂ)) volume 0 1 :=
    (hgc.mul hmode).intervalIntegrable 0 1
  simpa only [stripFourierCoeff, Complex.ofReal_zero, zero_mul, add_zero, sub_mul] using
    intervalIntegral.integral_sub hIf hIg

/-- A bound for the actual holomorphic corrections when both the angle
and the original analytic right-hand side vary. All norms on the inputs
are supremum bounds on the wider strip, rather than assumptions on an
independently supplied coefficient sequence. -/
theorem analytic_rotation_solve_variation {R t r s D M γ τ α β : ℝ}
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (htR : t < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hβ : β ∈ diophantineAngles γ τ)
    {p : ℕ} (hp : τ ≤ p)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (fourierStrip R)) (hg : DifferentiableOn ℂ g (fourierStrip R))
    (hpf : Periodic f 1) (hpg : Periodic g 1)
    (hFzero : stripFourierCoeff f 0 0 = 0) (hGzero : stripFourierCoeff g 0 0 = 0)
    (hM : ∀ z, |z.im| ≤ t → ‖g z‖ ≤ M) (hD : ∀ z, |z.im| ≤ t → ‖f z - g z‖ ≤ D)
    {z : ℂ} (hz : |z.im| ≤ s) :
    let q := Real.exp (-(2 * Real.pi * (t - r)))
    ‖fourierSeries (fun k => stripFourierCoeff f k 0 / rotationDivisor α k) z -
      fourierSeries (fun k => stripFourierCoeff g k 0 / rotationDivisor β k) z‖ ≤
      ((1 + q) / (1 - q)) *
      ((fourierPowerLoss p (r - s) / (4 * γ)) * D +
       ((2 * Real.pi / (4 * γ) ^ 2) * fourierPowerLoss (2 * p + 1) (r - s) * |α - β|) * M) := by
  let c := fun k => stripFourierCoeff f k 0
  let d := fun k => stripFourierCoeff g k 0
  let e := fun w => f w - g w
  let q := Real.exp (-(2 * Real.pi * (t - r)))
  let Q := (1 + q) / (1 - q)
  let A := fourierPowerLoss p (r - s) / (4 * γ)
  let B := (2 * Real.pi / (4 * γ) ^ 2) * fourierPowerLoss (2 * p + 1) (r - s) * |α - β|
  change ‖fourierSeries (fun k => c k / rotationDivisor α k) z -
      fourierSeries (fun k => d k / rotationDivisor β k) z‖ ≤ Q * (A * D + B * M)
  have hR : 0 < R := hs.trans (hsr.trans (hrt.trans htR))
  have ht : 0 ≤ t := hs.le.trans (hsr.le.trans hrt.le)
  have hgap := sub_pos.mpr hsr
  have hA : 0 ≤ A := by dsimp [A, fourierPowerLoss]; positivity
  have hB : 0 ≤ B := by dsimp [B, fourierPowerLoss]; positivity
  have hf_bound (z : ℂ) (hz : |z.im| ≤ t) : ‖f z‖ ≤ D + M := by
    rw [← sub_add_cancel (f z) (g z)]
    exact (norm_add_le _ _).trans (add_le_add (hD z hz) (hM z hz))
  have he : DifferentiableOn ℂ e (fourierStrip R) := hf.sub hg
  have hpe : Periodic e 1 := fun w => by simp [e, hpf w, hpg w]
  have hec (k : ℤ) : stripFourierCoeff e k 0 = c k - d k := stripFourierCoeff_zero_sub hR hf hg k
  have hc := stripFourierCoeff_summable ht htR hrt hf hpf hf_bound
  obtain ⟨hd, hdM⟩ := stripFourierCoeff_mass ht htR hrt hg hpg hM
  obtain ⟨heS, heM⟩ := stripFourierCoeff_mass ht htR hrt he hpe hD
  simp only [hec] at heS
  have heM' : fourierMass r (fun k => c k - d k) ≤ D * Q := by simpa only [fourierMass, hec] using heM
  calc
    _ ≤ A * fourierMass r (fun k => c k - d k) + B * fourierMass r d :=
      analytic_rotation_equation_variation hsr hγ hα hβ hp hFzero hGzero hc hd heS hz
    _ ≤ A * (D * Q) + B * (M * Q) :=
      add_le_add (mul_le_mul_of_nonneg_left heM' hA) (mul_le_mul_of_nonneg_left hdM hB)
    _ = _ := by ring

#print axioms analytic_rotation_solve_variation

end
end BasinCrisis
