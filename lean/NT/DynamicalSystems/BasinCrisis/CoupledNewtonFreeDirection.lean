import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFixedTangentPivot

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The pure slow direction at the diagonal reference fold. -/
def newtonPureSlow (s : ℝ) : NewtonDirections (NewtonAnalytic s) := (0,1,0,0,0)

def fixedFreeDirectionCost (C F Y M Q : ℝ) : ℝ :=
  2 + 2*F + 2*Y + 2*M + Q*(1+2*C)

theorem tangent_free_parameter_small {s δ : ℝ} (hs : 0 < s)
    (B : CoupledNewtonData (NewtonAnalytic s)) (S : NewtonSlowReduction (NewtonAnalytic s))
    (y0 yv : NewtonAnalytic s) (hT : ‖B.T.val‖ ≤ δ)
    (hPivot : (1/2:ℝ) ≤ ‖newtonMean hs (B.tangentColumn S yv)‖) :
    ‖(B.reduceTangent (newtonMean hs) S y0 yv).vq‖ ≤ 2*δ := by
  have h := newtonMean_div_bound hs (K:=2) (by norm_num) B.T (B.tangentColumn S yv)
    (by simpa using hPivot)
  change ‖-newtonMean hs B.T / newtonMean hs (B.tangentColumn S yv)‖ ≤ _
  rw [neg_div, norm_neg]
  exact h.trans (mul_le_mul_of_nonneg_left hT (by norm_num))

set_option maxHeartbeats 1000000 in
/-- The free vector has unit slow mean. Its difference from the pure
reference slow direction is small in terms of the fixed-width response
estimates, with no dependence on the inhomogeneous residual. -/
theorem fixed_free_direction_close {s δ C F Y M Q : ℝ} (hs : 0 < s)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hQ : 0 ≤ Q)
    (hF₀ : 0 ≤ F) (hY₀ : 0 ≤ Y) (hM₀ : 0 ≤ M)
    (B : CoupledNewtonData (NewtonAnalytic s)) (S : NewtonSlowReduction (NewtonAnalytic s))
    (y0 yv tq : NewtonAnalytic s)
    (hT : ‖B.T.val‖ ≤ δ) (hC : ‖(B.tangentColumn S yv).val‖ ≤ C)
    (hPivot : (1/2:ℝ) ≤ ‖newtonMean hs (B.tangentColumn S yv)‖)
    (hF : ‖S.fastv.val‖ ≤ F*δ) (hY : ‖yv.val‖ ≤ Y*δ) (hM : ‖S.mv‖ ≤ M*δ)
    (hMean : newtonMean hs yv = 0)
    (htq : ‖tq.val‖ ≤ Q*(1+2*C)*δ) :
    let W := B.reduceTangent (newtonMean hs) S y0 yv
    let pq := directionq S W yv tq
    newtonMean hs pq.2.1 = 1 ∧
      newtonDirectionSize (pq-newtonPureSlow s) ≤ fixedFreeDirectionCost C F Y M Q*δ := by
  let W := B.reduceTangent (newtonMean hs) S y0 yv
  let pq := directionq S W yv tq
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  have hvq : ‖W.vq‖ ≤ 2*δ := tangent_free_parameter_small hs B S y0 yv hT hPivot
  have hlin {u : ℝ} {v : ℝ} (h : 0 ≤ u) (hv : v ≤ u*δ) : v ≤ u :=
    hv.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁ h)
  have hprod (b B₀ : ℝ) (hb₀ : 0 ≤ b) (hB₀ : 0 ≤ B₀) (hb : b ≤ B₀*δ) :
      ‖W.vq‖*b ≤ (2*B₀)*δ := by
    calc
      _ ≤ (2*δ)*B₀ := mul_le_mul hvq (hlin hB₀ hb) hb₀ (by positivity)
      _ = _ := by ring
  change newtonMean hs pq.2.1 = 1 ∧ newtonDirectionSize (pq-newtonPureSlow s) ≤ _
  refine ⟨?_, (newtonDirectionSize_le _ _).2 ?_⟩
  · change newtonMean hs (W.vq • yv+1) = 1
    simp only [map_add,map_smul,hMean,smul_zero,zero_add,newtonMean_one]
  · let htgt := fixedFreeDirectionCost C F Y M Q
    have hb1 : 2*F ≤ htgt := by unfold htgt fixedFreeDirectionCost; nlinarith [mul_nonneg hQ hC₀]
    have hb2 : 2*Y ≤ htgt := by unfold htgt fixedFreeDirectionCost; nlinarith [mul_nonneg hQ hC₀]
    have hb3 : Q*(1+2*C) ≤ htgt := by unfold htgt fixedFreeDirectionCost; linarith
    have hb4 : 2*M ≤ htgt := by unfold htgt fixedFreeDirectionCost; nlinarith [mul_nonneg hQ hC₀]
    have hb5 : 2 ≤ htgt := by unfold htgt fixedFreeDirectionCost; nlinarith [mul_nonneg hQ hC₀]
    refine ⟨?_,?_,?_,?_,?_⟩
    · change ‖(W.vq • S.fastv).val-0‖ ≤ _
      rw [sub_zero]
      exact (norm_smul_le _ _).trans ((hprod _ _ (norm_nonneg _) hF₀ hF).trans (mul_le_mul_of_nonneg_right hb1 hδ))
    · change ‖(W.vq • yv).val + 1-1‖ ≤ _
      rw [add_sub_cancel_right]
      exact (norm_smul_le _ _).trans ((hprod _ _ (norm_nonneg _) hY₀ hY).trans (mul_le_mul_of_nonneg_right hb2 hδ))
    · change ‖tq.val-0‖ ≤ _
      rw [sub_zero]
      exact htq.trans (mul_le_mul_of_nonneg_right hb3 hδ)
    · change ‖W.vq*S.mv-0‖ ≤ _
      rw [sub_zero,norm_mul]
      exact (hprod _ _ (norm_nonneg _) hM₀ hM).trans (mul_le_mul_of_nonneg_right hb4 hδ)
    · change ‖W.vq-0‖ ≤ _
      rw [sub_zero]
      exact hvq.trans (mul_le_mul_of_nonneg_right hb5 hδ)

#print axioms tangent_free_parameter_small
#print axioms fixed_free_direction_close

end
end CoupledNewtonData
end BasinCrisis
