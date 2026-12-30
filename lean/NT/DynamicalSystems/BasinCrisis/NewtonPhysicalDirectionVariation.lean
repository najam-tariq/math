import NT.DynamicalSystems.BasinCrisis.NewtonPredictedJetVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem embedding_product_bound {s A B : ℝ} {a b : StripFunction s}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

set_option maxHeartbeats 700000 in
/-- The physical direction uses the actual moving tangent and scaled
slow normal vector. Its difference is bounded by the solved direction
difference, plus the frame variation times the old direction size. -/
theorem newton_physical_direction_variation {s K F W E : ℝ}
    (t u : NewtonAnalyticVector s) (P Q a b : NewtonAnalytic s)
    (p q : NewtonDirections (NewtonAnalytic s))
    (hK : 1 ≤ K) (ht : newtonVectorSup t ≤ K)
    (hP : ‖P.val‖ ≤ K) (ha : ‖a.val‖ ≤ K) (hb : ‖b.val‖ ≤ K)
    (hΔt : newtonVectorSup (t-u) ≤ F) (hΔP : ‖(P-Q).val‖ ≤ F) (hΔa : ‖(a-b).val‖ ≤ F)
    (hW : newtonDirectionSize q ≤ W) (hE : newtonDirectionSize (p-q) ≤ E) :
    newtonPhysicalVariationSize (newtonPhysicalVariationMap t P a p-
      newtonPhysicalVariationMap u Q b q) ≤ (1+K+K^2)*E+(1+2*K)*F*W := by
  have hF₀ := (newtonVectorSup_nonneg _).trans hΔt
  have hW₀ := (newtonDirectionSize_nonneg q).trans hW
  have hE₀ := (newtonDirectionSize_nonneg _).trans hE
  have hK₀ : 0 ≤ K := by linarith
  obtain ⟨ht₁,ht₂,ht₃⟩ := newtonVectorSup_coordinates ht
  obtain ⟨hd₁,hd₂,hd₃⟩ := newtonVectorSup_coordinates hΔt
  obtain ⟨hq₁,hq₂,hq₃,hq₄,hq₅⟩ := (newtonDirectionSize_le q W).1 hW
  obtain ⟨he₁,he₂,he₃,he₄,he₅⟩ := (newtonDirectionSize_le (p-q) E).1 hE
  have e (x y : StripFunction s) (hx : ‖x‖ ≤ K) (hxy : ‖x-y‖ ≤ F) :
      ‖x*p.2.2.1.val-y*q.2.2.1.val‖ ≤ K*E+F*W :=
    strip_product_difference hx hq₃ hxy he₃
  have hPa : ‖P.val*a.val‖ ≤ K^2 := (embedding_product_bound hP ha).trans_eq (by ring)
  have hPb : ‖P.val*a.val-Q.val*b.val‖ ≤ 2*K*F :=
    (strip_product_difference hP hb hΔP hΔa).trans_eq (by ring)
  have hSlowFast := strip_product_difference hPa hq₂ hPb he₂
  have hSlow := strip_product_difference ha hq₂ hΔa he₂
  have hlarge : E ≤ (1+K+K^2)*E+(1+2*K)*F*W := by
    nlinarith [mul_nonneg hK₀ hE₀,mul_nonneg (sq_nonneg K) hE₀,
      mul_nonneg hF₀ hW₀,mul_nonneg hK₀ (mul_nonneg hF₀ hW₀)]
  apply max_le
  · apply max_le
    · change ‖t.1.val*p.2.2.1.val+0*p.1.val+0*p.2.1.val -
          (u.1.val*q.2.2.1.val+0*q.1.val+0*q.2.1.val)‖ ≤ _
      simp only [zero_mul,add_zero]
      exact (e _ _ ht₁ hd₁).trans (by
        nlinarith [mul_nonneg (sq_nonneg K) hE₀,mul_nonneg hK₀ (mul_nonneg hF₀ hW₀)])
    · apply max_le
      · change ‖t.2.1.val*p.2.2.1.val+1*p.1.val+(P.val*a.val)*p.2.1.val -
            (u.2.1.val*q.2.2.1.val+1*q.1.val+(Q.val*b.val)*q.2.1.val)‖ ≤ _
        simp only [one_mul]
        rw [show t.2.1.val*p.2.2.1.val+p.1.val+(P.val*a.val)*p.2.1.val -
            (u.2.1.val*q.2.2.1.val+q.1.val+(Q.val*b.val)*q.2.1.val) =
          (t.2.1.val*p.2.2.1.val-u.2.1.val*q.2.2.1.val)+(p.1.val-q.1.val)+
            ((P.val*a.val)*p.2.1.val-(Q.val*b.val)*q.2.1.val) by ring]
        exact ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (e _ _ ht₂ hd₂) he₁)) hSlowFast)).trans_eq (by ring)
      · change ‖t.2.2.val*p.2.2.1.val+0*p.1.val+a.val*p.2.1.val -
            (u.2.2.val*q.2.2.1.val+0*q.1.val+b.val*q.2.1.val)‖ ≤ _
        simp only [zero_mul,add_zero]
        rw [show t.2.2.val*p.2.2.1.val+a.val*p.2.1.val -
            (u.2.2.val*q.2.2.1.val+b.val*q.2.1.val) =
          (t.2.2.val*p.2.2.1.val-u.2.2.val*q.2.2.1.val)+(a.val*p.2.1.val-b.val*q.2.1.val) by ring]
        exact ((norm_add_le _ _).trans (add_le_add (e _ _ ht₃ hd₃) hSlow)).trans (by
          have he := mul_le_mul_of_nonneg_right (show 2*K ≤ 1+K+K^2 by
            nlinarith [sq_nonneg (K-1)]) hE₀
          have hd := mul_le_mul_of_nonneg_right (show 2 ≤ 1+2*K by linarith)
            (mul_nonneg hF₀ hW₀)
          linarith [show 2*(F*W)=2*F*W by ring,
            show (1+2*K)*(F*W)=(1+2*K)*F*W by ring])
  · exact max_le (he₄.trans hlarge) (he₅.trans hlarge)

/-- The physical scale is the actual analytic exponential of the
log scale. This estimate uses its already bounded older value. -/
theorem newton_analytic_exp_difference {s : ℝ} (a b : NewtonAnalytic s)
    (h₁ : ‖(a-b).val‖ < 1) (h₂ : ‖(newtonAnalyticExp b).val‖ ≤ 2) :
    ‖(newtonAnalyticExp a-newtonAnalyticExp b).val‖ ≤ 4*‖(a-b).val‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  change ‖(newtonAnalyticExp a).val z-(newtonAnalyticExp b).val z‖ ≤ _
  rw [newtonAnalyticExp_eval,newtonAnalyticExp_eval]
  have h := ((a-b).val.norm_coe_le_norm z)
  have he := Complex.locally_lipschitz_exp (r:=1) (by norm_num) le_rfl (b.val z) (a.val z) (h.trans_lt h₁)
  have hs : ‖Complex.exp (b.val z)‖ ≤ 2 := by
    rw [← newtonAnalyticExp_eval]
    exact ((newtonAnalyticExp b).val.norm_coe_le_norm z).trans h₂
  exact he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) h (norm_nonneg _)
    (by norm_num)).trans_eq (by ring))

#print axioms newton_analytic_exp_difference
#print axioms newton_physical_direction_variation

end
end CoupledNewtonData
end BasinCrisis
