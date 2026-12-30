import NT.DynamicalSystems.BasinCrisis.NewtonLiteralPhysicalCorrection

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- The saved physical displacement and the two physical parameter
increments, read on a narrower direction strip. -/
def NewtonLiteralStepWitness.refinedPhysical
    {A : NewtonDeckAmbient} {s w α L e e' δ ε ρ K t : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K) (ht : t ≤ newtonFiveWork s w i 2) :
    NewtonPhysicalVariation t :=
  let hT := ht.trans P.directionWidth
  (X.old.logInputs hT hT).phys (newtonDirectionRestrict ht P.p)

private theorem physical_single_size {t α K e : ℝ} (I : NewtonAmbientLogInputs t t α)
    (p : NewtonDirections (NewtonAnalytic t)) (hK : 2 ≤ K) (he : 0 ≤ e)
    (hT : newtonVectorSup I.tangentWide ≤ K) (hP : ‖I.PWide.val‖ ≤ K) (hA : ‖I.scaleWide.val‖ ≤ K)
    (hDir : newtonDirectionSize p ≤ K^46*e) : newtonPhysicalVariationSize (I.phys p) ≤ K^49*e := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have h₁ : 1+K+K^2 ≤ 2*K^2 := by nlinarith [sq_nonneg (K-2)]
  have hE := mul_nonneg (pow_nonneg hK₀ 46) he
  have hNorm := newtonPhysicalVariationMap_norm_le I.tangentWide I.PWide I.scaleWide hK₁ hT hP hA p
  calc
    _ ≤ (1+K+K^2)*newtonDirectionSize p := hNorm
    _ ≤ (1+K+K^2)*(K^46*e) := mul_le_mul_of_nonneg_left hDir (by positivity)
    _ ≤ (2*K^2)*(K^46*e) := mul_le_mul_of_nonneg_right h₁ hE
    _ ≤ (K*K^2)*(K^46*e) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (by positivity)) hE
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3800 in
/-- Bounds for the saved physical corrections on any narrower
direction strip. At the refined width their difference absorbs both
the change in the frame and the difference of the solved directions. -/
theorem literal_witnessed_physical_budget
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D E r a C K t : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (ha : newtonFiveWork s w i 0 ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hCk : C ≤ K) (hK : 2 ≤ K)
    (hK₀ : 0 ≤ K₀) (hOld : K₀ ≤ K) (hE : 0 ≤ E) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (hDir : newtonDirectionSize (newtonDirectionRestrict ht (P.p-Q.p)) ≤ K^130*(E+f*(D+|α-β|))) :
    newtonPhysicalVariationSize (P.refinedPhysical ht) ≤ K^49*e ∧
      newtonPhysicalVariationSize (Q.refinedPhysical ht) ≤ K^49*f ∧
      newtonPhysicalVariationSize (P.refinedPhysical ht-Q.refinedPhysical ht) ≤ K^134*(E+f*(D+|α-β|)) := by
  let d := D+|α-β|
  let htP := ht.trans P.directionWidth
  let htQ := ht.trans Q.directionWidth
  let I := X.old.logInputs htP htP
  let J := Y.old.logInputs htQ htQ
  let p := newtonDirectionRestrict ht P.p
  let q := newtonDirectionRestrict ht Q.p
  have h₀ := newtonFiveWork_lt (s:=s) hw i 0
  have h₁ := newtonFiveWork_lt (s:=s) hw i 1
  have h₂ : t < newtonFiveWork s w i 1 := ht.trans_lt h₁
  have hg : 1/((newtonFiveWork s w i 1-t)/2) ≤ K :=
    (one_div_le_one_div_of_le (half_pos (sub_pos.mpr h₁)) (by linarith)).trans ((hCauchy 1).trans hOld)
  have hFrames := literal_stage_physical_frames_from_seed_tube X Y h₀ h₂ (h₀.le.trans ha)
    hPair hXseed hYseed hρ hRoom jets hCk hK ((hCauchy 0).trans hOld) hg
  have B : NewtonPhysicalFramePair (K:=K) (d:=d) I J := by
    dsimp only at hFrames
    dsimp only [I,J,htP,htQ,d]
    with_reducible exact hFrames
  have hPop := pow_le_pow_left₀ hK₀ hOld 46
  have hp : newtonDirectionSize p ≤ K^46*e :=
    (newtonDirectionRestrict_size ht P.p).trans
      (P.directionSize.trans (mul_le_mul_of_nonneg_right hPop he))
  have hq : newtonDirectionSize q ≤ K^46*f :=
    (newtonDirectionRestrict_size ht Q.p).trans
      (Q.directionSize.trans (mul_le_mul_of_nonneg_right hPop hf))
  have hpq : newtonDirectionSize (p-q) ≤ K^130*(E+f*d) := by
    change newtonDirectionSize (newtonDirectionRestrict ht P.p-newtonDirectionRestrict ht Q.p) ≤ _
    rw [← newtonDirectionRestrict_sub]
    exact hDir
  have hd : 0 ≤ d := add_nonneg (dist_nonneg.trans hPair) (abs_nonneg _)
  have hP' := physical_single_size I p hK he B.newTangent B.newTilt B.newScale hp
  have hQ' := physical_single_size J q hK hf B.oldTangent B.oldTilt B.oldScale hq
  have hOut := B.physical_comparison p q hK hd hE hf hq hpq
  change newtonPhysicalVariationSize (I.phys p) ≤ K^49*e ∧
    newtonPhysicalVariationSize (J.phys q) ≤ K^49*f ∧
    newtonPhysicalVariationSize (I.phys p-J.phys q) ≤ K^134*(E+f*d)
  exact ⟨hP',hQ',hOut⟩

#print axioms literal_witnessed_physical_budget

end
end CoupledNewtonData
end BasinCrisis
