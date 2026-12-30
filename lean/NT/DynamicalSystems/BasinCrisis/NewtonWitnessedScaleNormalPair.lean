import NT.DynamicalSystems.BasinCrisis.NewtonScaleNormalActualPair

namespace BasinCrisis
namespace CoupledNewtonData

open Metric

noncomputable section

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4500 in
/-- The actual four old and new slow frames satisfy the mixed normal
budget. The derivative assumptions are on the common seed tube;
the normal predictions, increments, and errors are those of the
recorded old solve and admitted next paths. -/
theorem literal_witnessed_scale_normal_pair
    {A : NewtonDeckAmbient} {s w α β L e e' f' δ ε ρ K₀ D E r a C K t m : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L e hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (hm : m < t) (hUm : newtonFiveWork s w i 4 < m)
    (ha : newtonFiveWork s w i 0 ≤ a) (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β|+K^49*e ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (higher : NewtonProjectedScaleJets A a β r K)
    (hCK : 25*C ≤ K) (hK : 2 ≤ K) (he : 0 ≤ e) (he₁ : e ≤ 1) (hE : 0 ≤ E) (hSmall : K^51*e ≤ 1)
    (hK₀ : 0 ≤ K₀) (hOld : K₀ ≤ K)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (htm : 1/((t-m)/2) ≤ K) (hmU : 1/((m-newtonFiveWork s w i 4)/2) ≤ K)
    (hDir : newtonDirectionSize (newtonDirectionRestrict ht (P.p-Q.p)) ≤ K^130*(E+e*(D+|α-β|))) :
    NewtonScaleNormalPair (K:=K) (e:=e) (d:=D+|α-β|) (g:=E+e*(D+|α-β|))
      P.residualLog.F P.nextScaleFrame Q.residualLog.F Q.nextScaleFrame
      (P.residualLog.prediction P.residualWidth P.p) (Q.residualLog.prediction Q.residualWidth Q.p) := by
  let W := P.scaleTaylorData
  let Z := Q.scaleTaylorData
  let d := D+|α-β|
  have hd : 0 ≤ d := add_nonneg (dist_nonneg.trans hPair) (abs_nonneg _)
  have hg : 0 ≤ E+e*d := add_nonneg hE (mul_nonneg he hd)
  have hed : e*d ≤ E+e*d := le_add_of_nonneg_left hE
  have hCK' : C ≤ K := by linarith [jets.bound_nonneg]
  have hM : 0 ≤ K^49*e := mul_nonneg (pow_nonneg higher.nonneg 49) he
  have hRoom₀ : ρ+D+|α-β| ≤ r := by linarith
  have hw₀ : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K :=
    fun k => (hCauchy k).trans hOld
  obtain ⟨hX,hY,hB⟩ := literal_saved_old_scale_frames P Q ha hPair hXseed hYseed hρ hRoom₀ jets hCK' hK hw₀
  have hXp := literal_stage_shifted_tangent_normals_small X (P.residualWidth.le.trans P.directionWidth) hXseed
  have hYp := literal_stage_shifted_tangent_normals_small Y (Q.residualWidth.le.trans Q.directionWidth) hYseed
  have hρ₁ : ρ ≤ 1 := hρ.trans (by norm_num)
  have hTX : ‖W.X.tangent.2.1‖ ≤ 1 ∧ ‖W.X.tangent.2.2‖ ≤ 1 := ⟨hXp.1.trans hρ₁,hXp.2.trans hρ₁⟩
  have hTY : ‖Z.X.tangent.2.1‖ ≤ 1 ∧ ‖Z.X.tangent.2.2‖ ≤ 1 := ⟨hYp.1.trans hρ₁,hYp.2.trans hρ₁⟩
  obtain ⟨h1,h2,h3⟩ := literal_witnessed_physical_budget P Q ht ha hPair hXseed hYseed hρ hRoom₀ jets
    hCK' hK hK₀ hOld hE he he hCauchy hDir
  obtain ⟨hP,hQ,hΔ⟩ := literal_witnessed_scale_predicted_frame_pair P Q ht hm hUm ha hPair hYseed
    hRoom₀ jets hCK hK he hE htm hmU h1 h2 h3
  have hAmbient := literal_witnessed_scale_ambient_errors P Q ht (hUm.trans hm).le ha hPair hYseed
    hRoom jets higher he hE h1 h2 h3
  dsimp only at hAmbient
  exact scale_normal_pair_from_columns W Z P.scaleTaylorFrameReads Q.scaleTaylorFrameReads
    hK he he₁ hd hg hed hSmall hX hY hTX hTY hB hP hQ hΔ hAmbient.1 hAmbient.2.1 hAmbient.2.2

#print axioms literal_witnessed_scale_normal_pair

end
end CoupledNewtonData
end BasinCrisis
