import NT.DynamicalSystems.BasinCrisis.NewtonRetainedPairLossBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

theorem stage_tangent_size_of_seed_radius
    {A : NewtonDeckAmbient} {s w α L E ρ : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L E hw i)
    (h : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ) :
    newtonVectorSup (newtonLiftTangent (newtonMeasuredActive_lt s hw i) X.path.k) ≤ 1+ρ := by
  let q := newtonMeasuredActive_lt s hw i
  have hρ : 0 ≤ ρ := dist_nonneg.trans h
  have h₁ := (newtonActiveSample_seed_bounds q X.path.k X.old.scaleLog X.path.μ X.path.ν α h).2.1
  apply newtonVectorSup_le_of_eval (by positivity)
  intro z
  let v := newtonVectorEval (newtonLiftTangent q X.path.k) z
  have he : v = (v-newtonTangentUnit)+newtonTangentUnit := by abel
  change ‖v‖ ≤ _
  rw [he]
  have ht : ‖newtonTangentUnit‖ = 1 := by norm_num [newtonTangentUnit,Prod.norm_def]
  exact ((norm_add_le _ _).trans (add_le_add (h₁ z) ht.le)).trans_eq (by ring)

private theorem stage_path_dist_of_seed_radius
    {A : NewtonDeckAmbient} {s w α L E ρ : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L E hw i)
    (h : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (z : fourierStrip (newtonFiveWork s w i 0)) :
    dist (newtonLiftPath X.path.k X.path.μ X.path.ν z) (newtonSeedInput α z) ≤ ρ := by
  let q := newtonMeasuredActive_lt s hw i
  obtain ⟨hk,_,_,hμ,hν⟩ := newtonActiveSample_seed_bounds q X.path.k X.old.scaleLog X.path.μ X.path.ν α h
  exact (newtonSeed_path_dist X.path.k X.path.μ X.path.ν α (stripInclusion q.le z)).trans_le
    (max_le (hk z) (max_le hμ hν))

set_option maxHeartbeats 1250000 in
/-- The actual stage comparison uses the same seed tube as the older
iterate. In particular, raw columns and moving-read data need no
extra closeness assumptions when both stage observations lie in
their seed radius and both paths fit the older seed ball. -/
theorem literal_stage_retained_powers_from_seed_tube
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D E t u r K ρ a C : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (ht : t < newtonFiveWork s w i 0) (hu : u < t) (ha : t ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hResidual : NewtonLiteralPairResidual X Y E) (hE : 0 ≤ E) (h₂ : 0 ≤ e₂)
    (hK : 2 ≤ K) (hKC : C ≤ K) (hρ : ρ ≤ 1/16)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hRoom : ρ+D+|α-β| ≤ r) (jets : NewtonUniformSeedJets A a β r C)
    (hAt : 1/((newtonFiveWork s w i 0-t)/2) ≤ K) (hTu : 1/((t-u)/2) ≤ K) :
    let r := newtonRestrict (hu.trans ht).le
    let B := X.old.coefficients.map r
    let B' := Y.old.coefficients.map r
    let d := D+|α-β|
    NewtonColumnsBound (retainedTopDifference B B') (K^21*d) ∧
      ‖(r X.old.input.fastDiagonal-r Y.old.input.fastDiagonal).val‖ ≤ K^21*d ∧
      NewtonResidualsBound (retainedTopDifference B B') (K^16*(E+e₂*d)) ∧
      ‖(B.heightRhs-B'.heightRhs).val‖ ≤ E := by
  let c (z : fourierStrip t) := newtonSeedInput β z
  let h := newtonMeasuredActive_lt s hw i
  have hD : 0 ≤ D := dist_nonneg.trans hPair
  have hball (z : fourierStrip t) : closedBall (c z) r ⊆ A.tube :=
    jets.tube z (z.property.le.trans ha)
  have hy (z : fourierStrip t) :
      newtonLiftPath Y.path.k Y.path.μ Y.path.ν z ∈ closedBall (c z) r :=
    (stage_path_dist_of_seed_radius Y hYseed (stripInclusion ht.le z)).trans (by linarith [abs_nonneg (α-β)])
  have hx (z : fourierStrip t) :
      newtonLiftPath X.path.k X.path.μ X.path.ν z ∈ closedBall (c z) r := by
    let x := newtonLiftPath X.path.k X.path.μ X.path.ν z
    let y := newtonLiftPath Y.path.k Y.path.μ Y.path.ν z
    have hxy : dist x y ≤ D+|α-β| := by
      rw [dist_eq_norm]
      exact (literal_centered_pair_path_inputs X Y hPair).2.2.2.2 (stripInclusion ht.le z)
    have hy' : dist y (c z) ≤ ρ := stage_path_dist_of_seed_radius Y hYseed (stripInclusion ht.le z)
    exact (dist_triangle x y (c z)).trans ((add_le_add hxy hy').trans (by linarith))
  have h₂nd (z : fourierStrip t) x (hx : x ∈ closedBall (c z) r) :
      ‖A.second x‖ ≤ K := (jets.second z (z.property.le.trans ha) x hx).trans hKC
  have h₁st (z : fourierStrip t) : ‖A.first (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z)‖ ≤ K :=
    (jets.first z (z.property.le.trans ha) _ (hy z)).trans hKC
  have hLX := (newtonActiveSample_seed_bounds h X.path.k X.old.scaleLog X.path.μ X.path.ν α hXseed).2.2.1
  have hLY := (newtonActiveSample_seed_bounds h Y.path.k Y.old.scaleLog Y.path.μ Y.path.ν β hYseed).2.2.1
  exact literal_stage_retained_pair_powers X Y ht hu hPair hResidual hE h₂ hK
    ((stage_tangent_size_of_seed_radius X hXseed).trans (by linarith))
    ((stage_tangent_size_of_seed_radius Y hYseed).trans (by linarith))
    (hLX.trans hρ) (hLY.trans hρ) c hball h₂nd h₁st hAt hTu hx hy

#print axioms literal_stage_retained_powers_from_seed_tube

end
end CoupledNewtonData
end BasinCrisis
