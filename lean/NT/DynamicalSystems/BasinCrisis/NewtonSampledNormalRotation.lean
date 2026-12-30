import NT.DynamicalSystems.BasinCrisis.NewtonLogRotationEstimate
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem newtonVectorSup_coordinates {s D : ℝ} {u : NewtonAnalyticVector s}
    (h : newtonVectorSup u ≤ D) : ‖u.1.val‖ ≤ D ∧ ‖u.2.1.val‖ ≤ D ∧ ‖u.2.2.val‖ ≤ D :=
  ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

/-- Quantitative comparison of the actual normal read from two bounded
raw samples. Both samples keep their genuine inverse phase tangents. -/
theorem sampled_normal_rotation_variation {s M A : ℝ} (X Y : NewtonSampledColumns s)
    (hx : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖)
    (hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1.val z‖)
    (ht : newtonVectorSup X.tangent ≤ M) (hf : newtonVectorSup Y.fast ≤ M)
    (hg : newtonVectorSup Y.slow ≤ M)
    (hdt : newtonVectorSup (X.tangent-Y.tangent) ≤ A)
    (hdf : newtonVectorSup (X.fast-Y.fast) ≤ A)
    (hdg : newtonVectorSup (X.slow-Y.slow) ≤ A) :
    NewtonNormalDifferenceBound (X.normal hx) (Y.normal hy) ((1+2*M)^2*A) := by
  let k := (X.reciprocal hx).val
  let l := (Y.reciprocal hy).val
  have hk : ‖k‖ ≤ 2 :=
    (newtonAnalyticReciprocal_bound X.tangent.1 (by norm_num) hx).trans_eq (by norm_num)
  have hl : ‖l‖ ≤ 2 :=
    (newtonAnalyticReciprocal_bound Y.tangent.1 (by norm_num) hy).trans_eq (by norm_num)
  have hT := newtonVectorSup_coordinates ht
  have hΔ := newtonVectorSup_coordinates hdt
  have hd : ‖k-l‖ ≤ 4*A :=
    (stripReciprocal_diff_le_four X.tangent.1.val Y.tangent.1.val hx hy).trans
      (mul_le_mul_of_nonneg_left hΔ.1 (by norm_num))
  have component {t t' u₀ u₁ v₀ v₁ : StripFunction s}
      (ht : ‖t‖ ≤ M) (hu : ‖v₀‖ ≤ M)
      (hδt : ‖t-t'‖ ≤ A) (hδ₀ : ‖u₀-v₀‖ ≤ A) (hδ₁ : ‖u₁-v₁‖ ≤ A) :
      ‖u₁-(k*u₀)*t - (v₁-(l*v₀)*t')‖ ≤ (1+2*M)^2*A := by
    have hp := strip_product_difference hk hu hd hδ₀
    have hn : ‖l*v₀‖ ≤ 2*M := (norm_mul_le _ _).trans (mul_le_mul hl hu (norm_nonneg _) (by norm_num))
    rw [show u₁-(k*u₀)*t-(v₁-(l*v₀)*t') = (u₁-v₁)-(t*(k*u₀)-t'*(l*v₀)) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add hδ₁ (strip_product_difference ht hn hδt hp)).trans_eq
      (by ring))
  have hF := newtonVectorSup_coordinates hf
  have hG := newtonVectorSup_coordinates hg
  have hΔF := newtonVectorSup_coordinates hdf
  have hΔG := newtonVectorSup_coordinates hdg
  exact ⟨component hT.2.1 hF.1 hΔ.2.1 hΔF.1 hΔF.2.1,
    component hT.2.1 hG.1 hΔ.2.1 hΔG.1 hΔG.2.1,
    component hT.2.2 hF.1 hΔ.2.2 hΔF.1 hΔF.2.2,
    component hT.2.2 hG.1 hΔ.2.2 hΔG.1 hΔG.2.2⟩

set_option maxHeartbeats 600000 in
/-- The comparison applies to the actual sampled log-row response of
two admitted old states. The increment bounds refer to their actual
normal predictions, with the sampled Hessian columns retained. -/
theorem NewtonOldState.log_response_rotation_variation
    {R S W U T H t s α β M A d E : ℝ}
    {I : NewtonAdmissiblePath R} {J : NewtonAdmissiblePath S} {hI : W < R} {hJ : W < S}
    (X : NewtonOldState I hI α) (Y : NewtonOldState J hJ β) (hL : Y.L = X.L)
    (hU : U ≤ W) (hT : T ≤ W) (hH : H ≤ W)
    (hHU : H < U) (hHT : H < T) (ht : t < H) (hs : s < t)
    (htan : newtonVectorSup X.raw.tangent ≤ M)
    (hf : newtonVectorSup Y.raw.fast ≤ M) (hg : newtonVectorSup Y.raw.slow ≤ M)
    (hdt : newtonVectorSup (X.raw.tangent-Y.raw.tangent) ≤ A)
    (hdf : newtonVectorSup (X.raw.fast-Y.raw.fast) ≤ A)
    (hdg : newtonVectorSup (X.raw.slow-Y.raw.slow) ≤ A)
    (p : NewtonDirections (NewtonAnalytic U)) (q : NewtonDirections (NewtonAnalytic T))
    (hd : NormalBlockBound (newtonIncrementBlock ((Y.logInputs hT hH).prediction hHT q)) d)
    (he : NormalBlockBound (newtonIncrementBlock
      ((X.logInputs hU hH).prediction hHU p-(Y.logInputs hT hH).prediction hHT q)) E) :
    ‖(newtonRestrict (hs.trans ht).le
      ((X.logInputs hU hH).response hHU p-(Y.logInputs hT hH).response hHT q)).val‖ ≤
      8*E + 64*d*((1+2*M)^2*A+
        ‖(Y.logInputs hT hH).F.P.val‖/((H-t)/2)*|α-β|+(((t-s)/2)⁻¹)*|α-β|) := by
  have hN := sampled_normal_rotation_variation X.raw Y.raw X.tangentLower Y.tangentLower
    htan hf hg hdt hdf hdg
  exact slow_log_response_rotation_variation ht hs (X.logInputs hU hH).F (Y.logInputs hT hH).F
    hL (hN.restrict hH) hd he

#print axioms sampled_normal_rotation_variation
#print axioms NewtonOldState.log_response_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
