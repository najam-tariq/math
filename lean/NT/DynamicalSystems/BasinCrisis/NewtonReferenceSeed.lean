import NT.DynamicalSystems.BasinCrisis.NewtonLiteralReferenceJet
import NT.DynamicalSystems.BasinCrisis.SlowLogStrip
import NT.DynamicalSystems.BasinCrisis.NewtonTubeIteration

namespace BasinCrisis

open Set
noncomputable section

private theorem newtonRefFastNorm : ‖ambientFastDirection‖ = 1 := by
  norm_num [ambientFastDirection,newtonFastUnit,Prod.norm_def]
private theorem newtonRefSlowNorm : ‖ambientSlowDirection‖ = 1 := by
  norm_num [ambientSlowDirection,newtonSlowUnit,Prod.norm_def]

def newtonSeedInput (α : ℝ) (θ : ℂ) : NewtonParameterizedState :=
  (newtonReferenceCircle θ,0,(α:ℂ))

def newtonSeedTangentNonzero : newtonTangentUnit.1 ≠ 0 := one_ne_zero

theorem newtonSeedTangentFrame_inverse (v : NewtonFrameVec) :
    (newtonBaseFrame newtonTangentUnit newtonSeedTangentNonzero).symm v = v := by
  change (v.1/1,v.2.1-v.1/1*0,v.2.2-v.1/1*0) = v
  simp

private theorem fastCoordinate_norm_le (v : NewtonFrameVec) : ‖v.2.1‖ ≤ ‖v‖ :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem slowCoordinate_norm_le (v : NewtonFrameVec) : ‖v.2.2‖ ≤ ‖v‖ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The actual seed normal block is close to the diagonal if the
ambient first derivative is close to the literal reference jet.
The reference fast column may have nonzero phase component. -/
theorem newtonSeed_normal_block_close {L δ ε σ : ℝ}
    (θ : ℂ) (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (hD : ‖D-complexReferenceAxisJet L δ ε θ 0‖ ≤ σ) :
    let N := newtonNormalBlock (newtonStatePartial D).toLinearMap newtonTangentUnit newtonSeedTangentNonzero
    ‖N.lam-(L:ℂ)‖ ≤ σ ∧ ‖N.b‖ ≤ σ ∧ ‖N.c‖ ≤ σ ∧ ‖N.a-1‖ ≤ σ := by
  let A := complexReferenceAxisJet L δ ε θ 0
  have he := (D-A).le_opNorm ambientFastDirection
  have he' := (D-A).le_opNorm ambientSlowDirection
  rw [newtonRefFastNorm,mul_one] at he
  rw [newtonRefSlowNorm,mul_one] at he'
  have hf : ‖D ambientFastDirection - (complexReferenceShear δ θ,(L:ℂ),0)‖ ≤ σ := by
    have hh := he.trans hD
    change ‖D ambientFastDirection-A ambientFastDirection‖ ≤ _ at hh
    rwa [complexReferenceAxisJet_fast] at hh
  have hs : ‖D ambientSlowDirection - (0,0,1)‖ ≤ σ := by
    have hh := he'.trans hD
    change ‖D ambientSlowDirection-A ambientSlowDirection‖ ≤ _ at hh
    rwa [complexReferenceAxisJet_slow,complexReferenceRadialDerivative_zero,mul_zero,sub_zero] at hh
  dsimp only [newtonNormalBlock]
  rw [newtonSeedTangentFrame_inverse,newtonSeedTangentFrame_inverse]
  change ‖(D ambientFastDirection).2.1-(L:ℂ)‖ ≤ σ ∧
    ‖(D ambientSlowDirection).2.1‖ ≤ σ ∧ ‖(D ambientFastDirection).2.2‖ ≤ σ ∧
    ‖(D ambientSlowDirection).2.2-1‖ ≤ σ
  exact ⟨(fastCoordinate_norm_le _).trans hf,
    by simpa only [Prod.snd_sub,Prod.fst_sub,sub_zero] using (fastCoordinate_norm_le _).trans hs,
    by simpa only [Prod.snd_sub,sub_zero] using (slowCoordinate_norm_le _).trans hf,
    (slowCoordinate_norm_le _).trans hs⟩

private def diagonalSeedBlock (s L : ℝ) : NormalBlock (StripFunction s) :=
  ⟨BoundedContinuousFunction.const (fourierStrip s) (L:ℂ),0,0,1⟩

/-- Starting with the literal reference circle and zero scale gives
both small residuals for a perturbation with small value and ambient
first-jet errors there. The normal block is the read of the actual
ambient derivative, not a chosen independent approximation. -/
theorem perturbed_seed_two_residuals {s L δ ε η α σ : ℝ}
    (hL : 3 ≤ L) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1/8)
    (G : NewtonParameterizedState → NewtonFrameVec)
    (hValue : ∀ θ : fourierStrip s, ‖G (newtonSeedInput α θ) -
      complexLiteralReference L δ ε η (newtonSeedInput α θ)‖ ≤ σ)
    (hJet : ∀ θ : fourierStrip s,
      ‖fderiv ℂ G (newtonSeedInput α θ) - complexReferenceAxisJet L δ ε θ 0‖ ≤ σ)
    (N : NormalBlock (StripFunction s)) (hNh : HolomorphicStripNormal N)
    (hRead : ∀ θ : fourierStrip s, stripNormalAt N θ =
      newtonNormalBlock (newtonStatePartial (fderiv ℂ G (newtonSeedInput α θ))).toLinearMap
        newtonTangentUnit newtonSeedTangentNonzero) :
    ∃ P : StripFunction s, ‖P‖ ≤ 1/4 ∧ ‖P‖ ≤ 2*σ ∧ StripHolomorphic P ∧
      SlowGraphEquation α N P ∧
      (∀ θ : fourierStrip s, ‖G (newtonSeedInput α θ)-newtonReferenceCircle ((θ:ℂ)+(α:ℂ))‖ ≤ σ) ∧
      (∀ θ : fourierStrip s, ‖Complex.log (slowBaseN N P θ)‖ ≤ 2*σ) := by
  have hPoint θ :
      ‖(stripNormalAt N θ).lam-(L:ℂ)‖ ≤ σ ∧ ‖(stripNormalAt N θ).b‖ ≤ σ ∧
      ‖(stripNormalAt N θ).c‖ ≤ σ ∧ ‖(stripNormalAt N θ).a-1‖ ≤ σ := by
    rw [hRead θ]
    exact newtonSeed_normal_block_close θ (fderiv ℂ G (newtonSeedInput α θ)) (hJet θ)
  have hN : NearStripNormal s N L := by
    intro θ
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hPoint θ
    exact ⟨h₁.trans hσ₁,h₂.trans hσ₁,h₃.trans hσ₁,h₄.trans hσ₁⟩
  obtain ⟨P,hP,_⟩ := holomorphic_slow_graph α N hL hN hNh
  let J := diagonalSeedBlock s L
  have hJ : NearStripNormal s J L := by
    intro θ
    constructor <;> norm_num [stripNormalAt,J,diagonalSeedBlock]
  have hEq : SlowGraphEquation α J 0 := by
    intro θ
    change 0 = (1*0-0)/((L:ℂ)-0*0)
    simp
  have h₁ : ‖N.lam-J.lam‖ ≤ σ :=
    (BoundedContinuousFunction.norm_le hσ).2 fun z => (hPoint z).1
  have h₂ : ‖N.b-J.b‖ ≤ σ := by
    change ‖N.b-0‖ ≤ _
    rw [sub_zero]
    exact (BoundedContinuousFunction.norm_le hσ).2 fun z => (hPoint z).2.1
  have h₃ : ‖N.c-J.c‖ ≤ σ := by
    change ‖N.c-0‖ ≤ _
    rw [sub_zero]
    exact (BoundedContinuousFunction.norm_le hσ).2 fun z => (hPoint z).2.2.1
  have h₄ : ‖N.a-J.a‖ ≤ σ :=
    (BoundedContinuousFunction.norm_le hσ).2 fun z => (hPoint z).2.2.2
  have hSlope : ‖P‖ ≤ 2*σ := by
    simpa only [sub_zero] using slow_graph_block_stability hL hN hJ hσ h₁ h₂ h₃ h₄ hP.1
      (by simp) hP.2.2 hEq
  refine ⟨P,hP.1,hSlope,hP.2.1,hP.2.2,?_,?_⟩
  · intro θ
    have hh := hValue θ
    rw [newtonSeedInput,complexLiteralReference_carries_circle] at hh
    exact hh
  · intro θ
    let n := slowBaseN N P θ
    have hn : ‖n-1‖ ≤ (5/4)*σ := by
      change ‖N.a θ+N.c θ*P θ-1‖ ≤ _
      have hproduct : ‖N.c θ*P θ‖ ≤ σ*(1/4) := by
        rw [norm_mul]
        exact mul_le_mul (hPoint θ).2.2.1 ((P.norm_coe_le_norm θ).trans hP.1)
          (norm_nonneg _) hσ
      rw [show N.a θ+N.c θ*P θ-1 = (N.a θ-1)+N.c θ*P θ by ring]
      exact (norm_add_le _ _).trans ((add_le_add (hPoint θ).2.2.2 hproduct).trans_eq (by ring))
    have hn' : ‖n-1‖ ≤ 1/2 := hn.trans (by linarith)
    have hlog := Complex.norm_log_one_add_half_le_self hn'
    rw [show 1+(n-1)=n by ring] at hlog
    change ‖Complex.log n‖ ≤ 2*σ
    exact hlog.trans (by linarith)

#print axioms newtonSeed_normal_block_close
#print axioms perturbed_seed_two_residuals

end
end BasinCrisis
