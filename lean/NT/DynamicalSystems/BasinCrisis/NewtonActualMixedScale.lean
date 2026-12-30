import NT.DynamicalSystems.BasinCrisis.NewtonMixedScaleOnRefinedStrip

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4700 in
/-- The actual scale residuals after restart satisfy the mixed
quadratic estimate. The three subdivisions below the original
residual strip accommodate the graph comparison and both further
Cauchy losses. -/
theorem literal_witnessed_mixed_scale
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ D E r a C K : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (hs : 0 < s) (hw₁ : w ≤ 1) (ha : newtonFiveWork s w i 0 ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β|+K^49*e ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (higher : NewtonProjectedScaleJets A a β r K)
    (hCK : 25*C ≤ K) (hK : 2 ≤ K) (he : 0 ≤ e) (he₁ : e ≤ 1) (hE : 0 ≤ E) (hSmall : K^57*e ≤ 11/32)
    (hK₀ : 0 ≤ K₀) (h4K : 4*K₀ ≤ K)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (ht : newtonDifferenceTopWidth s w i 3 ≤ newtonFiveWork s w i 2)
    (hDir : newtonDirectionSize (newtonDirectionRestrict ht (P.p-Q.p)) ≤ K^130*(E+e*(D+|α-β|))) :
    ‖(newtonSampleScaleDefect X'.old.slowFrame X'.old.scaleLog-
      newtonSampleScaleDefect Y'.old.slowFrame Y'.old.scaleLog).val‖ ≤ K^1820*(e*(E+e*(D+|α-β|))) := by
  let U := newtonFiveWork s w i 4
  let m := newtonFiveWork s w i 3
  let V := newtonFiveWork s w (i+1) 0
  let d := D+|α-β|
  let g := E+e*d
  let W := newton_difference_widths hs hw hw₁ i
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hd : 0 ≤ d := add_nonneg hD (abs_nonneg _)
  have hg : 0 ≤ g := add_nonneg hE (mul_nonneg he hd)
  have hed : e*d ≤ g := le_add_of_nonneg_left hE
  have hsep : |α-β| ≤ d := le_add_of_nonneg_left hD
  have hOld : K₀ ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hKpos : 0 ≤ K := by linarith
  have hSmall' : K^51*e ≤ 1 := ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hK₁ (show 51 ≤ 57 by decide)) he).trans hSmall).trans (by norm_num)
  have hFour : 0 < (4:ℕ) := by decide
  have hLast (k : ℕ) : newtonFiveSubwork s w i k 4 4 = newtonFiveWork s w i (k+1) :=
    newtonFiveSubwork_end s w i k hFour
  have hGap (k l : ℕ) : 1/((newtonFiveSubwork s w i k 4 l-newtonFiveSubwork s w i k 4 (l+1))/2) ≤ K := by
    rw [newtonFiveSubwork_cauchy_cost hw i k l hFour]
    exact (mul_le_mul_of_nonneg_left (hCauchy k) (by norm_num)).trans h4K
  have htm : 1/((newtonDifferenceTopWidth s w i 3-m)/2) ≤ K := by
    change 1/((newtonDifferenceTopWidth s w i 3-newtonFiveWork s w i (2+1))/2) ≤ K
    rw [← hLast 2]
    exact hGap 2 3
  have hUm : U < m := newtonFiveWork_lt hw i 3
  have hNormal := literal_witnessed_scale_normal_pair P Q ht W.direction_above_height hUm ha hPair
    hXseed hYseed hρ hRoom jets higher hCK hK he he₁ hE hSmall' hK₀ hOld hCauchy htm
    ((hCauchy 3).trans hOld) hDir
  let R := newtonFiveSubwork s w i 4 4 1
  let T := newtonFiveSubwork s w i 4 4 2
  let S := newtonFiveSubwork s w i 4 4 3
  have hR : R < U := by simpa only [R,newtonFiveSubwork_zero] using newtonFiveSubwork_lt (s:=s) hw i 4 0 hFour
  have hT : T < R := newtonFiveSubwork_lt hw i 4 1 hFour
  have hS : S < T := newtonFiveSubwork_lt hw i 4 2 hFour
  have hV : V < S := by
    change newtonFiveWork s w (i+1) 0 < S
    rw [← newtonFiveWork_restart s w i]
    have hEnd : newtonFiveSubwork s w i 4 4 4 = newtonFiveWork s w i 5 := hLast 4
    rw [← hEnd]
    exact newtonFiveSubwork_lt hw i 4 3 hFour
  have hUR : 1/((U-R)/2) ≤ K := by simpa only [U,R,newtonFiveSubwork_zero] using hGap 4 0
  have hL : Q.residualLog.F.L = P.residualLog.F.L := Y.degree.trans X.degree.symm
  have hL' : Q.nextScaleFrame.L = P.nextScaleFrame.L := Y.degree.trans X.degree.symm
  let g₁ := newtonSampleScaleDefect P.nextScaleFrame (P.residualOldLog+P.η)
  let g₂ := newtonSampleScaleDefect Q.nextScaleFrame (Q.residualOldLog+Q.η)
  have hRest := (newtonMeasuredActive_lt s hw (i+1)).le
  rw [P.scaleTaylorRestart,Q.scaleTaylorRestart,← map_sub]
  change ‖(newtonRestrict hRest (g₁-g₂)).val‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (pow_nonneg hKpos 1820) (mul_nonneg he hg))).2
  intro z
  have hPoint := mixed_scale_residual_on_refined_strip hNormal hR hT hS hL hL' hK he he₁ hd hg hed hsep
    hUR (hGap 4 1) (hGap 4 2) hSmall P.residualOldLog Q.residualOldLog P.η Q.η
    P.scaleTaylorSolvedRow Q.scaleTaylorSolvedRow (stripInclusion hV.le z)
  dsimp only at hPoint
  have hz : stripInclusion ((hS.trans hT).trans hR).le (stripInclusion hV.le z) =
      stripInclusion hRest z := Subtype.ext rfl
  rw [hz] at hPoint
  change ‖g₁.val (stripInclusion hRest z)-g₂.val (stripInclusion hRest z)‖ ≤ _
  dsimp only [g₁,g₂,g,d]
  with_reducible exact hPoint

#print axioms literal_witnessed_mixed_scale

end
end CoupledNewtonData
end BasinCrisis
