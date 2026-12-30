import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticStrip

namespace BasinCrisis

noncomputable section

def newtonCohomologyLossConstant (p : ℕ) (γ : ℝ) : ℝ :=
  (p.factorial : ℝ) / (2*γ*Real.pi^p) * (1 + 4/Real.pi)

/-- The normalized scalar inverse loses at most `p+1` powers of an
available strip gap of at most one, with an explicit constant. The
integer `p` may be any upper bound on the Diophantine exponent. -/
theorem newton_analytic_cohomology_loss {R s γ τ α : ℝ} (hs : 0 < s) (hsR : s < R)
    (hgap : R-s ≤ 1) (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    {p : ℕ} (hp : τ ≤ p) (f : NewtonAnalytic R)
    (hf : newtonMean (hs.trans hsR) f = 0) :
    ∃ u : NewtonAnalytic s, newtonMean hs u = 0 ∧
      newtonCohomology s α u = newtonRestrict hsR.le f ∧
      ‖u.val‖ ≤ newtonCohomologyLossConstant p γ * ‖f.val‖ / (R-s)^(p+1) := by
  let δ := R-s
  let r := (s+R)/2
  let t := (r+R)/2
  have hsr : s < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrt : r < t := by dsimp [t]; linarith
  have htR : t < R := by dsimp [t]; linarith
  have hδ : 0 < δ := sub_pos.mpr hsR
  have hδ₁ : δ ≤ 1 := hgap
  obtain ⟨u, hu, hpu, hm, he, hb⟩ :=
    strip_cohomology_solve hs hsr hrt htR hγ hα hp f.val f.property.1 f.property.2 hf
  refine ⟨⟨u,hu,hpu⟩,hm,Subtype.ext he,?_⟩
  let q := Real.exp (-(2*Real.pi*(t-r)))
  have hq : (1+q)/(1-q) ≤ (1+4/Real.pi)/δ := by
    have h0 := fourier_geometric_gap_bound (sub_pos.mpr hrt)
    have hgapEq : 2*Real.pi*(t-r) = Real.pi*δ/2 := by dsimp [t,r,δ]; ring
    change (1+q)/(1-q) ≤ 1+2/(2*Real.pi*(t-r)) at h0
    refine h0.trans ?_
    rw [hgapEq]
    have hpos : 0 < Real.pi := Real.pi_pos
    have hrewrite : 1+2/(Real.pi*δ/2) = (δ+4/Real.pi)/δ := by
      field_simp
      norm_num
    rw [hrewrite]
    exact div_le_div_of_nonneg_right (add_le_add hδ₁ le_rfl) hδ.le
  have hgapEq : 2*Real.pi*(r-s) = Real.pi*δ := by dsimp [r,δ]; ring
  change ‖u‖ ≤ _
  change ‖u‖ ≤ 2*((p.factorial:ℝ)/(2*Real.pi*(r-s))^p/(4*γ)*(‖f.val‖*((1+q)/(1-q)))) at hb
  rw [hgapEq] at hb
  have hin : 0 ≤ (p.factorial:ℝ)/(Real.pi*δ)^p/(4*γ) := by positivity
  refine hb.trans ?_
  calc
    _ ≤ 2*((p.factorial:ℝ)/(Real.pi*δ)^p/(4*γ)*(‖f.val‖*((1+4/Real.pi)/δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _)) hin) (by norm_num)
    _ = _ := by
      change _ = newtonCohomologyLossConstant p γ * ‖f.val‖ / δ^(p+1)
      unfold newtonCohomologyLossConstant
      rw [mul_pow, pow_succ]
      have hpi := Real.pi_pos.ne'
      field_simp
      ring

#print axioms newton_analytic_cohomology_loss

end
end BasinCrisis
