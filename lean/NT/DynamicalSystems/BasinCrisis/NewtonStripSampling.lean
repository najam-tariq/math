import NT.DynamicalSystems.BasinCrisis.NewtonDirectionColumns

namespace BasinCrisis

open Set
noncomputable section

/-- Analytic strip input in terms of a literal function of complex
phase, with its own boundedness and period on the open strip. -/
structure NewtonStripSample {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : ℝ) (f : ℂ → E) (C : ℝ) : Prop where
  analytic : DifferentiableOn ℂ f (fourierStrip s)
  periodic : ∀ z ∈ fourierStrip s, f (z+1) = f z
  bound : ∀ z ∈ fourierStrip s, ‖f z‖ ≤ C

def newtonSampleScalar {s C : ℝ} {f : ℂ → ℂ} (hf : NewtonStripSample s f C) : NewtonAnalytic s := by
  let g := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : fourierStrip s => f z) hf.analytic.continuousOn.restrict C (fun z => hf.bound z z.property)
  refine ⟨g,hf.analytic.congr ?_,fun z => hf.periodic z z.property⟩
  intro z hz
  rw [stripExtend_apply _ hz]
  rfl

@[simp] theorem newtonSampleScalar_eval {s C : ℝ} {f : ℂ → ℂ}
    (hf : NewtonStripSample s f C) (z : fourierStrip s) :
    (newtonSampleScalar hf).val z = f z := rfl

theorem newtonSampleScalar_norm {s C : ℝ} {f : ℂ → ℂ} (hf : NewtonStripSample s f C) (hC : 0 ≤ C) :
    ‖(newtonSampleScalar hf).val‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).2 fun z => hf.bound z z.property

private theorem NewtonStripSample.phase {s C : ℝ} {f : ℂ → NewtonFrameVec} (hf : NewtonStripSample s f C) :
    NewtonStripSample s (fun z => (f z).1) C :=
  ⟨hf.analytic.fst,fun z hz => congrArg Prod.fst (hf.periodic z hz),
    fun z hz => (le_max_left _ _).trans (hf.bound z hz)⟩

private theorem NewtonStripSample.fast {s C : ℝ} {f : ℂ → NewtonFrameVec} (hf : NewtonStripSample s f C) :
    NewtonStripSample s (fun z => (f z).2.1) C :=
  ⟨hf.analytic.snd.fst,fun z hz => congrArg (fun x : NewtonFrameVec => x.2.1) (hf.periodic z hz),
    fun z hz => ((le_max_left _ _).trans (le_max_right _ _)).trans (hf.bound z hz)⟩

private theorem NewtonStripSample.slow {s C : ℝ} {f : ℂ → NewtonFrameVec} (hf : NewtonStripSample s f C) :
    NewtonStripSample s (fun z => (f z).2.2) C :=
  ⟨hf.analytic.snd.snd,fun z hz => congrArg (fun x : NewtonFrameVec => x.2.2) (hf.periodic z hz),
    fun z hz => ((le_max_right _ _).trans (le_max_right _ _)).trans (hf.bound z hz)⟩

def newtonSampleVector {s C : ℝ} {f : ℂ → NewtonFrameVec} (hf : NewtonStripSample s f C) :
    NewtonAnalyticVector s :=
  (newtonSampleScalar hf.phase,newtonSampleScalar hf.fast,newtonSampleScalar hf.slow)

@[simp] theorem newtonSampleVector_eval {s C : ℝ} {f : ℂ → NewtonFrameVec}
    (hf : NewtonStripSample s f C) (z : fourierStrip s) :
    newtonVectorEval (newtonSampleVector hf) z = f z := by
  exact Prod.ext rfl (Prod.ext rfl rfl)

/-- The phase lift is the identity in the phase coordinate plus an
analytic periodic displacement. The other two coordinates are
periodic without any lift term. -/
def newtonLiftEmbedding {s : ℝ} (k : NewtonAnalyticVector s) (z : ℂ) : NewtonFrameVec :=
  (z+stripExtend k.1.val z,stripExtend k.2.1.val z,stripExtend k.2.2.val z)

theorem newtonLiftEmbedding_differentiable {s : ℝ} (k : NewtonAnalyticVector s) :
    DifferentiableOn ℂ (newtonLiftEmbedding k) (fourierStrip s) := by
  exact (differentiableOn_id.add k.1.property.1).prodMk
    (k.2.1.property.1.prodMk k.2.2.property.1)

theorem newtonLiftEmbedding_deck {s : ℝ} (k : NewtonAnalyticVector s) (z : ℂ) :
    newtonLiftEmbedding k (z+1) = newtonLiftEmbedding k z + newtonTangentUnit := by
  unfold newtonLiftEmbedding
  rw [stripExtend_periodic k.1.property.2 z,stripExtend_periodic k.2.1.property.2 z,
    stripExtend_periodic k.2.2.property.2 z]
  change (z+1+stripExtend k.1.val z,_,_) = (z+stripExtend k.1.val z+1,_,_)
  apply Prod.ext
  · ring
  · simp [newtonTangentUnit]

def newtonLiftTangent {R s : ℝ} (h : s < R) (k : NewtonAnalyticVector R) :
    NewtonAnalyticVector s :=
  (1+newtonAnalyticDerivative h k.1,newtonAnalyticDerivative h k.2.1,newtonAnalyticDerivative h k.2.2)

/-- The tangent strip functions are derivatives of the literal lifted
embedding, not independent analytic samples. -/
theorem newtonLiftEmbedding_hasDerivAt {R s : ℝ} (h : s < R) (k : NewtonAnalyticVector R)
    (z : fourierStrip s) :
    HasDerivAt (newtonLiftEmbedding k) (newtonVectorEval (newtonLiftTangent h k) z) (z:ℂ) := by
  have hz : (z:ℂ) ∈ fourierStrip R := lt_trans z.property h
  have hd (f : NewtonAnalytic R) :=
    (f.property.1.differentiableAt ((isOpen_fourierStrip R).mem_nhds hz)).hasDerivAt
  exact ((hasDerivAt_id (z:ℂ)).add (hd k.1)).prodMk ((hd k.2.1).prodMk (hd k.2.2))

/-- A small periodic phase displacement gives a nonvanishing phase
component of the actual tangent on a narrower strip. -/
theorem newtonLiftTangent_phase_nonzero {R s : ℝ} (h : s < R) (k : NewtonAnalyticVector R)
    (hk : ‖k.1.val‖ / ((R-s)/2) ≤ 1/2) (z : fourierStrip s) :
    (newtonLiftTangent h k).1.val z ≠ 0 := by
  let v := newtonAnalyticDerivative h k.1
  have hv : ‖v.val z‖ ≤ 1/2 := (v.val.norm_coe_le_norm z).trans ((newtonAnalyticDerivative_bound h _).trans hk)
  have he : (newtonLiftTangent h k).1.val z = 1+v.val z := rfl
  intro hzero
  rw [he] at hzero
  have hneg : v.val z = -1 := by linear_combination hzero
  rw [hneg,norm_neg,norm_one] at hv
  norm_num at hv

#print axioms newtonSampleScalar_norm
#print axioms newtonSampleVector_eval
#print axioms newtonLiftEmbedding_deck
#print axioms newtonLiftEmbedding_hasDerivAt
#print axioms newtonLiftTangent_phase_nonzero

end
end BasinCrisis
