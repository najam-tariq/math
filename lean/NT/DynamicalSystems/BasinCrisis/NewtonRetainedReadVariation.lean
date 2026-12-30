import NT.DynamicalSystems.BasinCrisis.NewtonPhysicalDirectionVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem strip_mul_le_bound {s A B : ℝ} {a b : StripFunction s}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- The actual base-frame read, at a common work width, tracks the
separate sizes of the moving frame and the column being read. -/
theorem newton_base_read_variation {s K D A E : ℝ}
    (k l : NewtonAnalytic s) (t u x y : NewtonAnalyticVector s)
    (hlarge : 1 ≤ K) (hk : ‖k.val‖ ≤ K) (hl : ‖l.val‖ ≤ K) (hkl : ‖(k-l).val‖ ≤ D)
    (ht : newtonVectorSup t ≤ K) (htu : newtonVectorSup (t-u) ≤ D)
    (hY : newtonVectorSup y ≤ E) (hXY : newtonVectorSup (x-y) ≤ A) :
    newtonVectorSup (newtonBaseReadAnalytic k t x-newtonBaseReadAnalytic l u y) ≤
      (1+K^2)*A+2*K*D*E := by
  obtain ⟨_,ht₁,ht₂⟩ := newtonVectorSup_coordinates ht
  obtain ⟨_,hd₁,hd₂⟩ := newtonVectorSup_coordinates htu
  obtain ⟨hy,_,_⟩ := newtonVectorSup_coordinates hY
  obtain ⟨h0,h1,h2⟩ := newtonVectorSup_coordinates hXY
  have hK := (norm_nonneg _).trans hk
  have hD := (norm_nonneg _).trans hkl
  have hE := (norm_nonneg _).trans hy
  have hA := (norm_nonneg _).trans h0
  have hp := strip_product_difference hk hy hkl h0
  have hy₀ := strip_mul_le_bound hl hy
  have hside {a b v w : StripFunction s} (ha : ‖a‖ ≤ K) (hab : ‖a-b‖ ≤ D) (hvw : ‖v-w‖ ≤ A) :
      ‖v-(k.val*x.1.val)*a-(w-(l.val*y.1.val)*b)‖ ≤ (1+K^2)*A+2*K*D*E := by
    rw [show v-(k.val*x.1.val)*a-(w-(l.val*y.1.val)*b) =
      (v-w)-(a*(k.val*x.1.val)-b*(l.val*y.1.val)) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add hvw
      (strip_product_difference ha hy₀ hab hp))).trans_eq (by ring)
  refine max_le (hp.trans ?_) (max_le (hside ht₁ hd₁ h1) (hside ht₂ hd₂ h2))
  have hKA := mul_le_mul_of_nonneg_right (show K ≤ 1+K^2 by nlinarith [sq_nonneg (K-1)]) hA
  have hKDE := mul_le_mul_of_nonneg_right (show 1 ≤ 2*K by linarith) (mul_nonneg hD hE)
  nlinarith

/-- The old base read has a size bound without comparing it to a
possibly large new column. -/
theorem newton_base_read_size {s K E : ℝ} (k : NewtonAnalytic s)
    (t x : NewtonAnalyticVector s) (hK : 1 ≤ K)
    (hk : ‖k.val‖ ≤ K) (ht : newtonVectorSup t ≤ K) (hx : newtonVectorSup x ≤ E) :
    newtonVectorSup (newtonBaseReadAnalytic k t x) ≤ (1+K^2)*E := by
  obtain ⟨_,ht₁,ht₂⟩ := newtonVectorSup_coordinates ht
  obtain ⟨h0,h1,h2⟩ := newtonVectorSup_coordinates hx
  have hE : 0 ≤ E := (norm_nonneg _).trans h0
  have hp := strip_mul_le_bound hk h0
  have hside {a b : StripFunction s} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ E) :
      ‖b-(k.val*x.1.val)*a‖ ≤ (1+K^2)*E :=
    ((norm_sub_le _ _).trans (add_le_add hb (strip_mul_le_bound hp ha))).trans_eq (by ring)
  refine max_le (hp.trans ?_) (max_le (hside ht₁ h1) (hside ht₂ h2))
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (K-1)]) hE

/-- These are bounds on the primitive factors in the actual
shifted-frame read, including the exponential of the negative
shifted log. -/
structure NewtonReadFrameComparison {s α β : ℝ}
    (X : NewtonCoefficientInput s α) (Y : NewtonCoefficientInput s β) (K D : ℝ) : Prop where
  large : 1 ≤ K
  invNew : ‖X.k.val‖ ≤ K
  invOld : ‖Y.k.val‖ ≤ K
  invDiff : ‖(X.k-Y.k).val‖ ≤ D
  tangentNew : newtonVectorSup X.raw.tangent ≤ K
  tangentOld : newtonVectorSup Y.raw.tangent ≤ K
  tangentDiff : newtonVectorSup (X.raw.tangent-Y.raw.tangent) ≤ D
  tiltNew : ‖X.tilt.val‖ ≤ K
  tiltOld : ‖Y.tilt.val‖ ≤ K
  tiltDiff : ‖(X.tilt-Y.tilt).val‖ ≤ D
  shiftedTilt : ‖X.tiltShift.val‖ ≤ K
  shiftedTiltDiff : ‖(X.tiltShift-Y.tiltShift).val‖ ≤ D
  scale : ‖(newtonAnalyticExp X.logScale).val‖ ≤ K
  scaleDiff : ‖(newtonAnalyticExp X.logScale-newtonAnalyticExp Y.logScale).val‖ ≤ D
  invScale : ‖(newtonAnalyticExp (-X.logShift)).val‖ ≤ K
  invScaleDiff : ‖(newtonAnalyticExp (-X.logShift)-newtonAnalyticExp (-Y.logShift)).val‖ ≤ D

def newtonReadDiffCost (K D A E : ℝ) : ℝ := (1+K^2)*A+2*K*D*E

def newtonShiftedReadDiffCost (K D A E : ℝ) : ℝ :=
  (1+K)*newtonReadDiffCost K D A E+D*((1+K^2)*E)

theorem NewtonReadFrameComparison.shifted_read_difference {s α β K D A E : ℝ}
    {X : NewtonCoefficientInput s α} {Y : NewtonCoefficientInput s β}
    (h : NewtonReadFrameComparison X Y K D)
    (x y : NewtonAnalyticVector s) (hy : newtonVectorSup y ≤ E) (hd : newtonVectorSup (x-y) ≤ A) :
    newtonVectorSup (X.shiftedRead x-Y.shiftedRead y) ≤ newtonShiftedReadDiffCost K D A E := by
  let v := newtonBaseReadAnalytic X.k X.raw.tangent x
  let w := newtonBaseReadAnalytic Y.k Y.raw.tangent y
  have hw := newton_base_read_size Y.k Y.raw.tangent y h.large h.invOld h.tangentOld hy
  have hdiff := newton_base_read_variation X.k Y.k X.raw.tangent Y.raw.tangent x y
    h.large h.invNew h.invOld h.invDiff h.tangentNew h.tangentDiff hy hd
  have hz := (newtonVectorSup_nonneg _).trans hdiff
  obtain ⟨hd₀,hd₁,hd₂⟩ := newtonVectorSup_coordinates hdiff
  obtain ⟨_,_,hw₂⟩ := newtonVectorSup_coordinates hw
  have hK : 0 ≤ K := by linarith [h.large]
  have hDE := mul_nonneg ((norm_nonneg _).trans h.invDiff) ((newtonVectorSup_nonneg _).trans hw)
  have hs := strip_product_difference h.shiftedTilt hw₂ h.shiftedTiltDiff hd₂
  have hscale := strip_product_difference h.invScale hw₂ h.invScaleDiff hd₂
  unfold newtonShiftedReadDiffCost newtonReadDiffCost
  refine max_le (hd₀.trans (by nlinarith [mul_nonneg hK hz])) (max_le ?_ ?_)
  · change ‖v.2.1.val-X.tiltShift.val*v.2.2.val-(w.2.1.val-Y.tiltShift.val*w.2.2.val)‖ ≤ _
    rw [show v.2.1.val-X.tiltShift.val*v.2.2.val-(w.2.1.val-Y.tiltShift.val*w.2.2.val) =
      (v.2.1.val-w.2.1.val)-(X.tiltShift.val*v.2.2.val-Y.tiltShift.val*w.2.2.val) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add hd₁ hs)).trans_eq (by ring)
  · exact hscale.trans (by nlinarith)

#print axioms newton_base_read_variation
#print axioms newton_base_read_size
#print axioms NewtonReadFrameComparison.shifted_read_difference

end
end CoupledNewtonData
end BasinCrisis
