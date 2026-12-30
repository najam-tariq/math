import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogOperator
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonResidual

namespace BasinCrisis

noncomputable section

def newtonVectorSup {s : ℝ} (x : NewtonAnalyticVector s) : ℝ :=
  max ‖x.1.val‖ (max ‖x.2.1.val‖ ‖x.2.2.val‖)

theorem newtonVectorSup_nonneg {s : ℝ} (x : NewtonAnalyticVector s) : 0 ≤ newtonVectorSup x :=
  (norm_nonneg x.1.val).trans (le_max_left _ _)

theorem newtonVectorEval_norm_le {s : ℝ} (x : NewtonAnalyticVector s) (z : fourierStrip s) :
    ‖newtonVectorEval x z‖ ≤ newtonVectorSup x := by
  apply norm_newtonFrameVec_le
  · exact (x.1.val.norm_coe_le_norm z).trans (le_max_left _ _)
  · exact (x.2.1.val.norm_coe_le_norm z).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (x.2.2.val.norm_coe_le_norm z).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem newtonVectorSup_le_of_eval {s d : ℝ} (hd : 0 ≤ d) (x : NewtonAnalyticVector s)
    (h : ∀ z, ‖newtonVectorEval x z‖ ≤ d) : newtonVectorSup x ≤ d := by
  unfold newtonVectorSup
  apply max_le
  · exact (BoundedContinuousFunction.norm_le hd).2 fun z => (le_max_left _ _).trans (h z)
  · apply max_le
    · exact (BoundedContinuousFunction.norm_le hd).2 fun z =>
        ((le_max_left _ _).trans (le_max_right _ _)).trans (h z)
    · exact (BoundedContinuousFunction.norm_le hd).2 fun z =>
        ((le_max_right _ _).trans (le_max_right _ _)).trans (h z)

structure NewtonAmbientColumnTableBound {s : ℝ} (T : NewtonAmbientColumnTable s) (C : ℝ) : Prop where
  statePhase : newtonVectorSup T.statePhase ≤ C
  stateFast : newtonVectorSup T.stateFast ≤ C
  stateSlow : newtonVectorSup T.stateSlow ≤ C
  height : newtonVectorSup T.height ≤ C
  angle : newtonVectorSup T.angle ≤ C

theorem newtonColumnResponse_sup {R s C : ℝ} (hs : s ≤ R) (T : NewtonAmbientColumnTable s)
    (hT : NewtonAmbientColumnTableBound T C) (p : NewtonPhysicalVariation R) :
    newtonVectorSup (newtonColumnResponse hs T p) ≤
      C*(3*newtonVectorSup p.1 + ‖p.2.1‖ + ‖p.2.2‖) := by
  have hC : 0 ≤ C := (newtonVectorSup_nonneg T.statePhase).trans hT.statePhase
  apply newtonVectorSup_le_of_eval (by have hp := newtonVectorSup_nonneg p.1; positivity)
  intro z
  let Z := stripInclusion hs z
  let X := newtonVectorSup p.1
  let m := p.2.1
  let v := p.2.2
  change ‖newtonVectorEval
    (newtonVectorLinMul T.statePhase (newtonRestrict hs p.1.1) +
      newtonVectorLinMul T.stateFast (newtonRestrict hs p.1.2.1) +
      newtonVectorLinMul T.stateSlow (newtonRestrict hs p.1.2.2) +
      newtonVectorLinMul T.height (algebraMap ℂ (NewtonAnalytic s) m) +
      newtonVectorLinMul T.angle (algebraMap ℂ (NewtonAnalytic s) v)) z‖ ≤ _
  simp only [newtonVectorEval_add, newtonVectorLinMul_eval, newtonAlgebraMap_eval]
  have hb (a : ℂ) (T : NewtonAnalyticVector s) {A : ℝ}
      (ha : ‖a‖ ≤ A) (hT : newtonVectorSup T ≤ C) :
      ‖a • newtonVectorEval T z‖ ≤ A*C :=
    (norm_smul_le _ _).trans
      (mul_le_mul ha ((newtonVectorEval_norm_le T z).trans hT) (norm_nonneg _) ((norm_nonneg _).trans ha))
  have h1 : ‖p.1.1.val Z‖ ≤ X := (p.1.1.val.norm_coe_le_norm Z).trans (le_max_left _ _)
  have h2 : ‖p.1.2.1.val Z‖ ≤ X :=
    (p.1.2.1.val.norm_coe_le_norm Z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h3 : ‖p.1.2.2.val Z‖ ≤ X :=
    (p.1.2.2.val.norm_coe_le_norm Z).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht1 := hb _ _ h1 hT.statePhase
  have ht2 := hb _ _ h2 hT.stateFast
  have ht3 := hb _ _ h3 hT.stateSlow
  have ht4 := hb m T.height le_rfl hT.height
  have ht5 := hb v T.angle le_rfl hT.angle
  change ‖p.1.1.val Z • newtonVectorEval T.statePhase z +
    p.1.2.1.val Z • newtonVectorEval T.stateFast z + p.1.2.2.val Z • newtonVectorEval T.stateSlow z +
    m • newtonVectorEval T.height z + v • newtonVectorEval T.angle z‖ ≤ C*(3*X+‖m‖+‖v‖)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1 ht2)) ht3)) ht4)) ht5).trans_eq ?_)
  ring

theorem newtonTangentDirection_sup {R s : ℝ} (hs : s < R) (α : ℝ) (x : NewtonAnalyticVector R) :
    newtonVectorSup (newtonTangentDirection hs α x) ≤ newtonVectorSup x / ((R-s)/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := newtonTangentDirection_bounds hs α x
  have hgap := (half_pos (sub_pos.mpr hs)).le
  unfold newtonVectorSup
  exact max_le (h₁.trans (div_le_div_of_nonneg_right (le_max_left _ _) hgap))
    (max_le (h₂.trans (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hgap))
      (h₃.trans (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hgap)))

private theorem vector_strip_bounds {s d : ℝ} (x : NewtonAnalyticVector s)
    (h : newtonVectorSup x ≤ d) : movingTripleBound (newtonVectorStripValues x) d :=
  ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

/-- The actual log operator's estimate in terms of the physical
Newton direction. Only the shifted tangent term incurs a derivative
loss; the ambient column tables act without further strip loss. -/
theorem newtonAmbientLogResponse_width_bound {R s α B C : ℝ} (hs : s < R)
    (F : NewtonSlowOperatorFrame s α) (k : NewtonAnalytic s)
    (t f g : NewtonAnalyticVector s) (tWide : NewtonAnalyticVector R)
    (PWide scaleWide : NewtonAnalytic R) (fastTable slowTable : NewtonAmbientColumnTable s)
    (hk : ‖k.val‖ ≤ 2) (ht₁ : ‖t.2.1.val‖ ≤ 1) (ht₂ : ‖t.2.2.val‖ ≤ 1)
    (hf : ‖f.1.val‖ ≤ B) (hg : ‖g.1.val‖ ≤ B)
    (hFast : NewtonAmbientColumnTableBound fastTable C) (hSlow : NewtonAmbientColumnTableBound slowTable C)
    (p : NewtonDirections (NewtonAnalytic R)) :
    let u := newtonPhysicalVariationMap tWide PWide scaleWide p
    let W := max (newtonVectorSup u.1 / ((R-s)/2))
      (C*(3*newtonVectorSup u.1+‖u.2.1‖+‖u.2.2‖))
    ‖(newtonAmbientLogResponse hs F k t f g tWide PWide scaleWide fastTable slowTable p).val‖ ≤
      (5/3)*((3+6*B)*W) := by
  let u := newtonPhysicalVariationMap tWide PWide scaleWide p
  apply newtonAmbientLogResponse_bound hs F k t f g tWide PWide scaleWide fastTable slowTable hk ht₁ ht₂ hf hg p
  exact ⟨vector_strip_bounds _ ((newtonTangentDirection_sup hs α u.1).trans (le_max_left _ _)),
    vector_strip_bounds _ ((newtonColumnResponse_sup hs.le fastTable hFast u).trans (le_max_right _ _)),
    vector_strip_bounds _ ((newtonColumnResponse_sup hs.le slowTable hSlow u).trans (le_max_right _ _))⟩

#print axioms newtonColumnResponse_sup
#print axioms newtonTangentDirection_sup
#print axioms newtonAmbientLogResponse_width_bound

end
end BasinCrisis
