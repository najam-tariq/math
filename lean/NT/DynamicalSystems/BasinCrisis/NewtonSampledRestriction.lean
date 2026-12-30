import NT.DynamicalSystems.BasinCrisis.NewtonPathRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleRestriction

namespace BasinCrisis

noncomputable section

private theorem newtonVectorEval_ext {s : ℝ} {v w : NewtonAnalyticVector s}
    (h : ∀ z, newtonVectorEval v z = newtonVectorEval w z) : v = w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Subtype.ext
    ext z
    exact congrArg Prod.fst (h z)
  · apply Subtype.ext
    ext z
    exact congrArg (fun x : NewtonFrameVec => x.2.1) (h z)
  · apply Subtype.ext
    ext z
    exact congrArg (fun x : NewtonFrameVec => x.2.2) (h z)

def NewtonSampledColumns.restrict {s U : ℝ} (Y : NewtonSampledColumns s) (hU : U ≤ s) :
    NewtonSampledColumns U :=
  ⟨newtonAnalyticVectorRestrict hU Y.tangent,newtonAnalyticVectorRestrict hU Y.fast,
    newtonAnalyticVectorRestrict hU Y.slow,newtonAnalyticVectorRestrict hU Y.height,
    newtonAnalyticVectorRestrict hU Y.angle⟩

theorem newtonSampledColumns_restrict_width {R s U : ℝ} (I : NewtonAdmissiblePath R)
    (h : s < R) (hU : U ≤ s) (α : ℝ) :
    newtonSampledColumns I (lt_of_le_of_lt hU h) α = (newtonSampledColumns I h α).restrict hU := by
  unfold newtonSampledColumns NewtonSampledColumns.restrict
  congr 1 <;> exact newtonVectorEval_ext fun _ => rfl

private theorem sampleFirst_restrict_source {R T U : ℝ} (I : NewtonAdmissiblePath R)
    (hT : T ≤ R) (hU : U ≤ T) (w : NewtonParameterizedState) :
    (I.restrict hT).sampleFirst hU w = I.sampleFirst (hU.trans hT) w := by
  apply newtonVectorEval_ext
  intro z
  rw [NewtonAdmissiblePath.sampleFirst_eval,NewtonAdmissiblePath.sampleFirst_eval]
  let q := stripInclusion hU z
  change I.ambient.first (newtonLiftPath (newtonAnalyticVectorRestrict hT I.k) I.μ I.ν q) w =
    I.ambient.first (newtonLiftPath I.k I.μ I.ν q) w
  unfold newtonLiftPath
  rw [CoupledNewtonData.newtonLiftEmbedding_restrict_value hT I.k q]

theorem newtonSampledColumns_restrict_source {R T U : ℝ} (I : NewtonAdmissiblePath R)
    (hT : T ≤ R) (hU : U < T) (α : ℝ) :
    newtonSampledColumns (I.restrict hT) hU α = newtonSampledColumns I (lt_of_lt_of_le hU hT) α := by
  unfold newtonSampledColumns
  change (⟨newtonVectorShift U α (newtonLiftTangent hU (newtonAnalyticVectorRestrict hT I.k)),_,_,_,_⟩ :
    NewtonSampledColumns U) = _
  rw [CoupledNewtonData.newtonLiftTangent_restrict_source]
  congr 1 <;> exact sampleFirst_restrict_source I hT hU.le _

theorem NewtonSampledColumns.normal_restrict {s U : ℝ} (Y : NewtonSampledColumns s) (hU : U ≤ s)
    (ht : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1.val z‖) :
    (Y.restrict hU).normal (fun z => ht (stripInclusion hU z)) =
      newtonNormalRestrict hU (Y.normal ht) := by
  unfold NewtonSampledColumns.normal newtonNormalRestrict
  congr 1 <;> apply Subtype.ext <;> ext z <;> rfl

/-- The normalized bounded graph is determined by the normal block.
Recomputing it on a restriction therefore preserves the same graph. -/
theorem NewtonSlowOperatorFrame.slope_eq_of_normal {s α : ℝ} (F G : NewtonSlowOperatorFrame s α)
    (hN : F.N = G.N) : F.P = G.P := by
  obtain ⟨P,_,huniq⟩ := holomorphic_slow_graph α F.N.stripValues F.large F.near
    ⟨F.N.lam.property.1,F.N.b.property.1,F.N.c.property.1,F.N.a.property.1⟩
  have hG : SlowGraphEquation α F.N.stripValues G.P.val := hN.symm ▸ G.graph
  exact Subtype.ext
    ((huniq F.P.val ⟨F.small,F.P.property.1,F.graph⟩).trans
      (huniq G.P.val ⟨G.small,G.P.property.1,hG⟩).symm)

theorem newtonSampleScaleDefect_congr_frame {s α : ℝ} {F G : NewtonSlowOperatorFrame s α}
    (hN : F.N = G.N) (u : NewtonAnalytic s) :
    CoupledNewtonData.newtonSampleScaleDefect F u = CoupledNewtonData.newtonSampleScaleDefect G u := by
  have hP := F.slope_eq_of_normal G hN
  have hn : F.nSlow = G.nSlow := by unfold NewtonSlowOperatorFrame.nSlow; rw [hN,hP]
  apply Subtype.ext
  ext z
  rw [CoupledNewtonData.newtonSampleScaleDefect_eval,CoupledNewtonData.newtonSampleScaleDefect_eval,hn]

#print axioms newtonSampledColumns_restrict_width
#print axioms newtonSampledColumns_restrict_source
#print axioms NewtonSampledColumns.normal_restrict
#print axioms NewtonSlowOperatorFrame.slope_eq_of_normal
#print axioms newtonSampleScaleDefect_congr_frame

end
end BasinCrisis
