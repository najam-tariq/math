import NT.DynamicalSystems.BasinCrisis.SlowLogStrip

namespace BasinCrisis

noncomputable section

theorem stripNormal_delta_holomorphic {s : ℝ} {M N : NormalBlock (StripFunction s)}
    (hM : HolomorphicStripNormal M) (hN : HolomorphicStripNormal N) :
    HolomorphicStripNormal (M.delta N) :=
  ⟨stripHolomorphic_sub hM.lam hN.lam, stripHolomorphic_sub hM.b hN.b,
    stripHolomorphic_sub hM.c hN.c, stripHolomorphic_sub hM.a hN.a⟩

theorem slowLinearEquation_sub {s α : ℝ} {N H J : NormalBlock (StripFunction s)}
    {P V W : StripFunction s} (heV : SlowLinearEquation α N H P V)
    (heW : SlowLinearEquation α N J P W) :
    SlowLinearEquation α N (H.delta J) P (V-W) := by
  intro z
  have h₁ := heV z
  have h₂ := heW z
  simp only [slowLinearForcing, NormalBlock.delta, stripShift_apply,
    BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.mul_apply] at h₁ h₂ ⊢
  linear_combination h₁ - h₂

theorem slowMultiplierLinearVariation_sub {s : ℝ} (N H J : NormalBlock (StripFunction s))
    (P V W : StripFunction s) :
    slowMultiplierLinearVariation N H P V - slowMultiplierLinearVariation N J P W =
      slowMultiplierLinearVariation N (H.delta J) P (V-W) := by
  dsimp only [slowMultiplierLinearVariation, NormalBlock.delta]
  ring

private theorem newton_scale_mul_le {s : ℝ} {f g : StripFunction s} {a b : ℝ}
    (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) : ‖f*g‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf))

theorem log_response_error_from_block {s α L e : ℝ}
    {N H J : NormalBlock (StripFunction s)} (hL : 3 ≤ L)
    (hN : NearStripNormal s N L) (hHJ : NormalBlockBound (H.delta J) e)
    {P V W : StripFunction s} (hP : ‖P‖ ≤ 1/4)
    (he : SlowGraphEquation α N P)
    (hV : SlowLinearEquation α N H P V) (hW : SlowLinearEquation α N J P W) :
    let n := slowBaseN N P
    let hn : ∀ z, ‖n z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hN hP he z).2.1
    ‖stripSlowLogVariation n (slowMultiplierLinearVariation N H P V) hn -
      stripSlowLogVariation n (slowMultiplierLinearVariation N J P W) hn‖ ≤ (5/3)*e := by
  let n := slowBaseN N P
  let hn : ∀ z, ‖n z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hN hP he z).2.1
  let R := H.delta J
  let v := V - W
  have hv : SlowLinearEquation α N R P v := slowLinearEquation_sub hV hW
  -- The norm bound is for every bounded solution of the exact linear
  -- equation, even before using the analytic normalized witness.
  have hv_bound : ‖v‖ ≤ (5/4)*e := by
    have hsup : ‖v‖ ≤ (1/2)*‖v‖ + (5/8)*e := by
      have he₀ : 0 ≤ e := (norm_nonneg _).trans hHJ.a
      apply (BoundedContinuousFunction.norm_le (by positivity)).2
      intro z
      let w := stripTranslation s α z
      let D := slowBaseLambda α N P z
      let F := slowLinearForcing α R P
      have hD : (5/2 : ℝ) ≤ ‖D‖ := (slow_graph_triangularization hL hN hP he z).2.2
      have hn₀ : ‖n z‖ ≤ 37/32 := by
        have hh := norm_sub_norm_le (n z) (1:ℂ)
        rw [norm_one] at hh
        linarith [hn z]
      have heq : D*v z = n z*v w + F z := by
        have hq := hv z
        change D*v z - n z*v w = F z at hq
        linear_combination hq
      have hfor : ‖F z‖ ≤ (25/16)*e :=
        (F.norm_coe_le_norm z).trans (norm_slowLinearForcing hHJ hP)
      have ht : (5/2)*‖v z‖ ≤ (37/32)*‖v‖ + (25/16)*e := by
        calc
          _ ≤ ‖D*v z‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
          _ ≤ _ := by
            rw [heq]
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul]
            exact add_le_add (mul_le_mul hn₀ (v.norm_coe_le_norm w) (norm_nonneg _) (by norm_num)) hfor
      linarith [norm_nonneg v]
    linarith
  let f := slowMultiplierLinearVariation N H P V
  let g := slowMultiplierLinearVariation N J P W
  have hc : ‖N.c‖ ≤ 1/8 :=
    (BoundedContinuousFunction.norm_le (by norm_num)).2 fun z => (hN z).c
  have hfg : ‖f-g‖ ≤ (45/32)*e := by
    change ‖slowMultiplierLinearVariation N H P V - slowMultiplierLinearVariation N J P W‖ ≤ _
    rw [slowMultiplierLinearVariation_sub]
    unfold slowMultiplierLinearVariation
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hHJ.a
      (newton_scale_mul_le hHJ.c hP))) (newton_scale_mul_le hc hv_bound)).trans_eq (by ring))
  let inv := stripReciprocal n (by norm_num : (0:ℝ)<27/32) (fun z => slow_multiplier_lower (hn z))
  have hin : ‖inv‖ ≤ (32/27 : ℝ) := by
    simpa [inv] using stripReciprocal_norm_le n (by norm_num : (0:ℝ)<27/32)
      (fun z => slow_multiplier_lower (hn z))
  change ‖inv*f-inv*g‖ ≤ _
  rw [← mul_sub]
  exact (newton_scale_mul_le hin hfg).trans_eq (by ring)

theorem stripShift_add {s : ℝ} (α : ℝ) (h η : StripFunction s) :
    stripShift α (h+η) = stripShift α h + stripShift α η := rfl

/-- Updated scale defect after the actual log response is replaced by
the response to a linear block prediction. The exact block error and
the prediction error are kept separate. -/
theorem slow_scale_newton_with_predicted_block
    {s α L d e : ℝ} {N M H : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
    (hNh : HolomorphicStripNormal N) (hMh : HolomorphicStripNormal M)
    (hd : 0 ≤ d) (hΔ : NormalBlockBound (M.delta N) d)
    (hPred : NormalBlockBound ((M.delta N).delta H) e)
    {P Q V : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (hPh : StripHolomorphic P)
    (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q)
    (heV : SlowLinearEquation α N H P V) (h η : StripFunction s) :
    let n := slowBaseN N P
    let m := slowBaseN M Q
    let hn : ∀ z, ‖n z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hN hP heP z).2.1
    let hm : ∀ z, ‖m z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hM hQ heQ z).2.1
    let old := stripSlowLog n hn + h - stripShift α h
    let resp := stripSlowLogVariation n (slowMultiplierLinearVariation N H P V) hn
    old + (η - stripShift α η) + resp = 0 →
    ‖stripSlowLog m hm + (h+η) - stripShift α (h+η)‖ ≤ 8*d^2 + (5/3)*e := by
  dsimp only
  intro hsolve
  let Γ := M.delta N
  let n := slowBaseN N P
  let m := slowBaseN M Q
  let hn : ∀ z, ‖n z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hN hP heP z).2.1
  let hm : ∀ z, ‖m z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hM hQ heQ z).2.1
  let r := stripSlowLogVariation n (slowMultiplierLinearVariation N H P V) hn
  have hΓ := stripNormal_delta_holomorphic hMh hNh
  obtain ⟨W, hW, _⟩ := holomorphic_slow_linearization hL hN hNh hΔ hΓ hP hPh heP
  let r' := stripSlowLogVariation n (slowMultiplierLinearVariation N Γ P W) hn
  have hR : ‖stripSlowLog m hm - stripSlowLog n hn - r'‖ ≤ 8*d^2 :=
    slow_log_strip_remainder hL hN hM hd hΔ hP hQ heP heQ hW.1
  have hr : ‖r'-r‖ ≤ (5/3)*e :=
    log_response_error_from_block hL hN hPred hP heP hW.1 heV
  change ‖stripSlowLog m hm + (h+η) - stripShift α (h+η)‖ ≤ _
  rw [stripShift_add]
  have heq : stripSlowLog m hm + (h+η) - (stripShift α h + stripShift α η) =
      (stripSlowLog m hm - stripSlowLog n hn - r') + (r'-r) := by
    change stripSlowLog n hn + h - stripShift α h + (η - stripShift α η) + r = 0 at hsolve
    linear_combination hsolve
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hR hr)

#print axioms slowLinearEquation_sub
#print axioms log_response_error_from_block
#print axioms slow_scale_newton_with_predicted_block

end
end BasinCrisis
