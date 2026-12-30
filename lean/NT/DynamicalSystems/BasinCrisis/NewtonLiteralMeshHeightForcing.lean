import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedHeightBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

set_option maxHeartbeats 1300000 in
/-- Apply the fourth-row budget at the actual first refined scale
width, with eight equal subdivisions supplying both log gaps. -/
theorem literal_mesh_height_forcing_from_seed_tube
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D E r a C K : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ha : newtonFiveWork s w i 0 ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D) (hResidual : NewtonLiteralPairResidual X Y E)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hC : 0 ≤ C) (hCK : 25*C ≤ K)
    (hK : 2 ≤ K) (hK₀ : 0 ≤ K₀) (hRefined : 8*K₀ ≤ K) (hf : 0 ≤ f) (hE : 0 ≤ E)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (hh : newtonDifferenceScaleWidth s w i 1 < newtonFiveWork s w i 4) :
    ‖(newtonRestrict hh.le
      (newtonHeightDifferenceAt α β (P.residualLog.response P.residualWidth)
        (Q.residualLog.response Q.residualWidth) P.residualHeightDatum Q.residualHeightDatum Q.p Q.η
        (le_refl _))).val‖ ≤ K^84*(E+f*(D+|α-β|)) := by
  let v := newtonFiveSubwork s w i 4 8 1
  let u := newtonDifferenceScaleWidth s w i 1
  have he : u = newtonFiveSubwork s w i 4 8 2 := by
    unfold u newtonDifferenceScaleWidth newtonFiveSubwork
    norm_num
  have h8 : 0 < (8:ℕ) := by decide
  have hv : v < newtonFiveWork s w i 4 := by
    simpa only [v,newtonFiveSubwork_zero] using newtonFiveSubwork_lt (s:=s) hw i 4 0 h8
  have hu : u < v := by
    rw [he]
    exact newtonFiveSubwork_lt hw i 4 1 h8
  have hOld : K₀ ≤ K := by linarith
  have hAll (k : ℕ) := (hCauchy k).trans hOld
  have hGapj (l : ℕ) :
      1/((newtonFiveSubwork s w i 4 8 l-newtonFiveSubwork s w i 4 8 (l+1))/2) ≤ K := by
    rw [newtonFiveSubwork_cauchy_cost hw i 4 l h8]
    exact (mul_le_mul_of_nonneg_left (hCauchy 4) (by norm_num)).trans hRefined
  have hvCost : 1/((newtonFiveWork s w i 4-v)/2) ≤ K := by
    simpa only [v,newtonFiveSubwork_zero] using hGapj 0
  have huCost : 1/((v-u)/2) ≤ K := by
    rw [he]
    exact hGapj 1
  have hForcing := literal_witnessed_height_forcing_from_seed_tube P Q
    (newtonFiveWork_lt hw i 0) (newtonFiveWork_lt hw i 1) (newtonFiveWork_lt hw i 2)
    (newtonFiveWork_lt hw i 3) hv hu ((newtonFiveWork_lt hw i 0).le.trans ha) hPair hResidual
    hXseed hYseed hρ hRoom jets hC hCK hK hK₀ hOld hf hE
    (hAll 0) (hAll 1) (hAll 2) (hAll 3) hvCost huCost
  dsimp only [u] at hForcing
  with_reducible exact hForcing

#print axioms literal_mesh_height_forcing_from_seed_tube

end
end CoupledNewtonData
end BasinCrisis
