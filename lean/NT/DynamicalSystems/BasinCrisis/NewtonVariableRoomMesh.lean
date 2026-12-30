import NT.DynamicalSystems.BasinCrisis.NewtonUniformSmallSeedAngleFamily

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric Filter Finset MeasureTheory NewtonOldState
open scoped Topology
noncomputable section

set_option maxHeartbeats 1700000 in
/-- Fix the analytic pivot radius before choosing how far the
continued path is allowed to move. Restricting the movement
allowance therefore does not cost pivot room. -/
theorem choose_literal_mixed_mesh_budgets_variable_room {s w ε C γ p : ℝ} {n m : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hε : 0 < ε) (hC : 0 ≤ C) (hγ : 0 < γ) (hp : 0 ≤ p) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/16 ∧ ∀ D>0, ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1/8 ∧
      ∀ ρ σ₂ : ℝ, 0 ≤ ρ → ρ ≤ b → 0 ≤ σ₂ → σ₂+C*D ≤ b →
        ∃ K E movement : ℕ → ℝ, 2*σ₀ ≤ E 0 ∧
          NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement ∧
          NewtonAngleMeshBudgets (1/2) p m K E movement := by
  obtain ⟨b,hb,hb₁,hSmall⟩ := literal_uniform_pivot_room (s₀:=s) (V:=3*s/4)
    (T:=s/2) (H:=s/4) (C:=C) (n:=n) (by linarith) (by linarith) hγ hε
  obtain ⟨K₀,hK₀,hCost⟩ := newtonFive_cost_budget (s:=s) (ρ:=1/16) hw hγ hε (by norm_num) hC n
  let a : ℝ := 2^(n+1)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  refine ⟨b,hb,hb₁,fun D hD => ?_⟩
  obtain ⟨σ₀,E,movement,hσ,hσ₁,hInit,hLim,hD',hMove,hErr,hPair⟩ :=
    newton_mixed_padded_schedule hD (show 2 ≤ K₀ by linarith) ha hp m
  refine ⟨σ₀,hσ,hσ₁,?_⟩
  intro ρ σ₂ hρ hρb hσ₂ hDr
  let K (i : ℕ) := K₀*a^i
  have hCst (i : ℕ) := hCost i
  have hlo (i : ℕ) : s ≤ newtonFiveWork s w i 0 :=
    (newtonWorkWidth_above_fixed (m:=5) (i:=0) (n:=i) hw (by decide) (by decide)).le
  have hAct (i : ℕ) :
      literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤ K i := by
    have hmono : literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤
        literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) (1/16) C := by
      unfold literalLogResponseCost
      have hgap := half_pos (sub_pos.mpr (newtonFiveWork_lt (s:=s) hw i 2))
      have hn : 0 ≤ max (2/((newtonFiveWork s w i 2-newtonFiveWork s w i 3)/2)) (8*C) :=
        (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hgap.le).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (by linarith [hρb.trans hb₁]) hn
    exact hmono.trans (hCst i).2.2.2.2.2.2
  have hTest (i : ℕ) : NewtonFirstTwoPivotTests (newtonFiveWork s w i 0) (3*s/4) ε ρ γ n := by
    have e := hSmall _ ρ σ₂ (hlo i) hρ hρb hσ₂ ((le_add_of_nonneg_right (mul_nonneg hC hD.le)).trans hDr)
    exact ⟨e.1,e.2.1,e.2.2.1⟩
  have hThird (i : ℕ) (d : ℝ) (hd : 0 ≤ d) (hdD : d ≤ D) :=
    (hSmall _ ρ (σ₂+C*d) (hlo i) hρ hρb (add_nonneg hσ₂ (mul_nonneg hC hd))
      ((add_le_add (le_refl σ₂) (mul_le_mul_of_nonneg_left hdD hC)).trans hDr)).2.2.2
  exact ⟨K,E,movement,hInit,
    ⟨hPair.errors,hLim,hPair.moves,hPair.summable_moves,hD',hMove,hErr,
      (fun i => (hCst i).1),(fun i => (hCst i).2.1),(fun i => (hCst i).2.2.1),
      (fun i => (hCst i).2.2.2.1),(fun i => (hCst i).2.2.2.2.1 2),
      (fun i => (hCst i).2.2.2.2.2.1),hAct,hTest,hThird⟩,hPair⟩

set_option maxHeartbeats 2650000 in
set_option maxRecDepth 4700 in
/-- Run the paired seed induction with the prescribed common
schedule. The seed radius and all tolerances are chosen by the
caller, independently of any intermediate solution. -/
theorem literal_uniform_angle_family_with_mesh
    {A : NewtonDeckAmbient} {s w a lo hi L δ ε r C D γ τ ηref : ℝ} {n : ℕ} {hw : 0 < w}
    (hA : NewtonAmbientReal A) (hs : 0 < s) (ha : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hL : 3 ≤ L) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 < D) (hγ : 0 < γ) (hn : τ ≤ n)
    {K E movement : ℕ → ℝ} {σ₀ σ σ₂ ρ Dangle : ℝ}
    (hσ₁ : σ₀ ≤ 1/8) (hE : 2*σ₀ ≤ E 0) (hσ : 0 ≤ σ) (hσsmall : σ ≤ σ₀)
    (hDangle : 0 ≤ Dangle)
    (hSeedMix : 3*Dangle+σ/((newtonSeedMidWidth s w-newtonFiveWork s w 0 0)/2)/2 ≤ 2*σ₀)
    (hRoom : ρ+2*(hi-lo)+D ≤ r)
    (base : NewtonLiteralMeshBudgets s w ε ρ C σ₂ D γ n K E movement)
    (pair : NewtonAngleMeshBudgets (1/2) (newtonPairedLossPrefactor n) 1820 K E movement) :
      ∀ tube : ∀ θ ∈ Icc lo hi, NewtonLiteralTubeData A a θ L δ ε r C σ σ₂ ρ D,
        (∀ θ ∈ Icc lo hi, NewtonProjectedScaleJets A a θ r C) →
        (∀ θ ∈ Icc lo hi, ∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.G (newtonSeedInput θ z)-complexLiteralReference L δ ε ηref (newtonSeedInput θ z)‖ ≤ σ) →
        (∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.first (newtonSeedInput θ z) newtonAmbientAngleUnit-newtonTangentUnit‖ ≤ 2*σ₀) →
        (∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.second (newtonSeedInput θ z) ((0,0,1):NewtonParameterizedState)‖ ≤ Dangle) →
        Nonempty (NewtonPairedAngleFamily A s w L δ ε ρ D hw (Icc lo hi ∩ diophantineAngles γ τ)) := by
  classical
  intro tube higher hVal hCol hDer
  let S := Icc lo hi ∩ diophantineAngles γ τ
  let hRa : newtonMeasuredOuter s w 0 ≤ a := hOuter
  have hσρ (θ : ℝ) (hθ : θ ∈ Icc lo hi) : σ ≤ ρ :=
    (le_add_of_nonneg_right (mul_nonneg hC hD.le)).trans (tube θ hθ).jetRoom
  have hSeedC : 2*σ ≤ E 0 := (mul_le_mul_of_nonneg_left hσsmall (by norm_num)).trans hE
  let ready (θ : ℝ) (hθ : θ ∈ S) : NewtonReadyAngleSeed (hw:=hw) (tube θ hθ.1) hRa (E 0) :=
    Classical.choice (literal_ready_angle_seed hA (tube θ hθ.1) hRa hL hσ (hσsmall.trans hσ₁)
      (hσρ θ hθ.1) hSeedC (hVal θ hθ.1))
  let seed (θ : ℝ) (hθ : θ ∈ S) := (ready θ hθ).stage
  have hSeed (θ : ℝ) (hθ : θ ∈ S) : (seed θ hθ).view = newtonActiveSeed (newtonFiveWork s w 0 0) θ :=
    (ready θ hθ).stage_view
  have hSeedTube (θ : ℝ) (hθ : θ ∈ Icc lo hi) (z : fourierStrip (newtonMeasuredOuter s w 0)) :
      newtonSeedInput θ z ∈ A.tube :=
    (tube θ hθ).jets.tube z (z.property.le.trans hRa) (mem_closedBall_self (tube θ hθ).jets.radius)
  have hInit (α : ℝ) (hα : α ∈ S) (β : ℝ) (hβ : β ∈ S) :
      NewtonLiteralPairResidual (seed α hα) (seed β hβ) (E 0*|α-β|) :=
    literal_ready_seed_pair_residual hA (tube α hα.1) (tube β hβ.1) hRa (ready α hα) (ready β hβ)
      hα.1 hβ.1 hL hσ (hσsmall.trans hσ₁) (hσρ α hα.1) hDangle hVal hSeedTube
      (fun θ hθ z => (hCol θ hθ z).trans hE) hDer (hSeedMix.trans hE)
  have hPairRoom (α : ℝ) (hα : α ∈ S) (β : ℝ) (hβ : β ∈ S) : ρ+2*|α-β|+D ≤ r := by
    have hα' := hα.1
    have hβ' := hβ.1
    have h : |α-β| ≤ hi-lo := abs_le.mpr ⟨by linarith [hα'.1,hβ'.2],by linarith [hα'.2,hβ'.1]⟩
    exact (show ρ+2*|α-β|+D ≤ ρ+2*(hi-lo)+D by linarith).trans hRoom
  obtain ⟨family,_,hPaired,hDistance⟩ := literal_realized_angle_family_from_budgets
    hs ha hOuter hγ (show S ⊆ _ from inter_subset_right) hn hε hPairRoom
    (fun θ hθ => tube θ hθ.1) (fun θ hθ => higher θ hθ.1) base pair seed hSeed hInit
  exact ⟨⟨K,E,movement,base.error_limit,family,hPaired,hDistance⟩⟩

#print axioms choose_literal_mixed_mesh_budgets_variable_room
#print axioms literal_uniform_angle_family_with_mesh

end
end CoupledNewtonData
end BasinCrisis
