import NT.DynamicalSystems.BasinCrisis.NewtonConstructedConjugacy
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralNeighborhood

namespace BasinCrisis

noncomputable section

private theorem phase_le (u : NewtonFrameVec) : ‖u.1‖ ≤ ‖u‖ :=
  le_max_left _ _

private theorem fast_le (u : NewtonFrameVec) : ‖u.2.1‖ ≤ ‖u‖ :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem slow_le (u : NewtonFrameVec) : ‖u.2.2‖ ≤ ‖u‖ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem newtonMovingTangent_lower {t : NewtonFrameVec} {ρ : ℝ}
    (hρ : ρ ≤ 1/16) (ht : ‖t-newtonTangentUnit‖ ≤ ρ) :
    (1/2:ℝ) ≤ ‖t.1‖ := by
  have he : ‖t.1-1‖ ≤ ρ := (phase_le (t-newtonTangentUnit)).trans ht
  have hn := norm_sub_norm_le (1:ℂ) t.1
  rw [norm_one,norm_sub_rev] at hn
  linarith

private theorem normal_read_entry_bound {x x₀ q u v : ℂ} {ρ a : ℝ}
    (hx : ‖x-x₀‖ ≤ ρ) (hq : ‖q‖ ≤ 2) (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ ρ) :
    ‖(x-(q*u)*v)-x₀‖ ≤ ρ+(2*a)*ρ := by
  have ha := (norm_nonneg u).trans hu
  have hb := mul_le_mul hq hu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have hp : ‖(q*u)*v‖ ≤ (2*a)*ρ := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul hb hv (norm_nonneg _) (mul_nonneg (by norm_num) ha)
  rw [show x-q*u*v-x₀ = (x-x₀)-(q*u)*v by ring]
  exact (norm_sub_le _ _).trans (add_le_add hx hp)

namespace NewtonSampledColumns

variable {s : ℝ}

/-- The reference phase shear is retained explicitly. Reading the
normal block in a moving tangent adds only a product of the phase
entry and the normal tilt. The slow column has zero reference phase. -/
theorem movingNormal_entry_bounds (X : NewtonSampledColumns s) {L ρ : ℝ}
    {c₀ : fourierStrip s → ℂ}
    (ht : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖)
    (hT : ∀ z, ‖newtonVectorEval X.tangent z-newtonTangentUnit‖ ≤ ρ)
    (hU : ∀ z, ‖c₀ z‖ ≤ ρ)
    (hf : ∀ z, ‖newtonVectorEval X.fast z-(c₀ z,(L:ℂ),0)‖ ≤ ρ)
    (hg : ∀ z, ‖newtonVectorEval X.slow z-(0,0,1)‖ ≤ ρ) (z : fourierStrip s) :
    let N := stripNormalAt (X.normal ht).stripValues z
    ‖N.lam-(L:ℂ)‖ ≤ ρ+4*ρ^2 ∧ ‖N.b‖ ≤ ρ+2*ρ^2 ∧
      ‖N.c‖ ≤ ρ+4*ρ^2 ∧ ‖N.a-1‖ ≤ ρ+2*ρ^2 := by
  let q := (X.reciprocal ht).val z
  let t := newtonVectorEval X.tangent z
  let f := newtonVectorEval X.fast z
  let g := newtonVectorEval X.slow z
  have hq : ‖q‖ ≤ 2 :=
    ((X.reciprocal ht).val.norm_coe_le_norm z).trans
      (newtonAnalyticReciprocal_bound X.tangent.1 (by norm_num : (0:ℝ)<1/2) ht |>.trans_eq (by norm_num))
  have ht₁ : ‖t.2.1‖ ≤ ρ := by
    simpa only [newtonTangentUnit,Prod.snd_sub,Prod.fst_sub,sub_zero] using
      (fast_le (t-newtonTangentUnit)).trans (hT z)
  have ht₂ : ‖t.2.2‖ ≤ ρ := by
    simpa only [newtonTangentUnit,Prod.snd_sub,sub_zero] using
      (slow_le (t-newtonTangentUnit)).trans (hT z)
  have hfp : ‖f.1‖ ≤ 2*ρ := by
    have hb : ‖f.1-c₀ z‖ ≤ ρ := (phase_le (f-(c₀ z,(L:ℂ),0))).trans (hf z)
    linarith [norm_sub_norm_le f.1 (c₀ z),hU z]
  have hgp : ‖g.1‖ ≤ ρ := by
    simpa only [Prod.fst_sub,sub_zero] using (phase_le (g-(0,0,1))).trans (hg z)
  have hff : ‖f.2.1-(L:ℂ)‖ ≤ ρ := (fast_le (f-(c₀ z,(L:ℂ),0))).trans (hf z)
  have hgf : ‖g.2.1-0‖ ≤ ρ := (fast_le (g-(0,0,1))).trans (hg z)
  have hfs : ‖f.2.2-0‖ ≤ ρ := (slow_le (f-(c₀ z,(L:ℂ),0))).trans (hf z)
  have hgs : ‖g.2.2-1‖ ≤ ρ := (slow_le (g-(0,0,1))).trans (hg z)
  change ‖(f.2.1-(q*f.1)*t.2.1)-(L:ℂ)‖ ≤ ρ+4*ρ^2 ∧
    ‖g.2.1-(q*g.1)*t.2.1‖ ≤ ρ+2*ρ^2 ∧ ‖f.2.2-(q*f.1)*t.2.2‖ ≤ ρ+4*ρ^2 ∧
    ‖(g.2.2-(q*g.1)*t.2.2)-1‖ ≤ ρ+2*ρ^2
  refine ⟨(normal_read_entry_bound hff hq hfp ht₁).trans_eq (by ring),?_,?_,
    (normal_read_entry_bound hgs hq hgp ht₂).trans_eq (by ring)⟩
  · simpa only [sub_zero] using (normal_read_entry_bound hgf hq hgp ht₁).trans_eq
      (show ρ+(2*ρ)*ρ=ρ+2*ρ^2 by ring)
  · simpa only [sub_zero] using (normal_read_entry_bound hfs hq hfp ht₂).trans_eq
      (show ρ+(2*(2*ρ))*ρ=ρ+4*ρ^2 by ring)

end NewtonSampledColumns

/-- A slow slope is forced by the slow-to-fast entry. Controlling that
entry alone gives a sharper small-slope bound than comparing all four
normal entries to the diagonal. -/
theorem slow_graph_norm_le_offdiagonal {s L α : ℝ} {N : NormalBlock (StripFunction s)}
    (hL : 3 ≤ L) (hN : NearStripNormal s N L) {P : StripFunction s}
    (hP : ‖P‖ ≤ 1/4) (hEq : SlowGraphEquation α N P) :
    ‖P‖ ≤ (4/5)*‖N.b‖ := by
  have h : ‖P‖ ≤ (1/2:ℝ)*‖P‖+(2/5:ℝ)*‖N.b‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    let u := P (stripTranslation s α z)
    let n := stripNormalAt N z
    have hu : ‖u‖ ≤ 1/4 := (P.norm_coe_le_norm _).trans hP
    have hc := slow_projective_contract hL (hN z) hu (by simp : ‖(0:ℂ)‖ ≤ 1/4)
    rw [sub_zero] at hc
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (P.norm_coe_le_norm
      (stripTranslation s α z)) (by norm_num : (0:ℝ) ≤ 1/2))
    have h0 : ‖slowProjective n 0‖ ≤ (2/5:ℝ)*‖N.b‖ := by
      have hq : (5/2:ℝ) ≤ ‖n.lam‖ := by
        simpa only [fastQuotient,mul_zero,sub_zero] using
          fast_quotient_bound hL (hN z) (by simp : ‖(0:ℂ)‖ ≤ 1/4)
      rw [slowProjective,slowNumerator,fastQuotient,mul_zero,mul_zero,zero_sub,sub_zero,
        norm_div,norm_neg]
      calc
        _ ≤ ‖N.b z‖ / (5/2:ℝ) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hq
        _ ≤ ‖N.b‖ / (5/2:ℝ) := div_le_div_of_nonneg_right (N.b.norm_coe_le_norm z) (by norm_num)
        _ = _ := by ring
    rw [hEq z]
    change ‖slowProjective n u‖ ≤ _
    have htri := norm_add_le (slowProjective n u-slowProjective n 0) (slowProjective n 0)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add hc' h0)
  linarith

#print axioms NewtonSampledColumns.movingNormal_entry_bounds
#print axioms slow_graph_norm_le_offdiagonal

end
end BasinCrisis
