import NT.DynamicalSystems.BasinCrisis.NewtonSampledReality

namespace BasinCrisis

open scoped ComplexConjugate
noncomputable section

def newtonReflectVector {s : ℝ} (v : NewtonAnalyticVector s) : NewtonAnalyticVector s :=
  (newtonReflect v.1,newtonReflect v.2.1,newtonReflect v.2.2)

theorem newtonVectorReal_eq {s : ℝ} {v : NewtonAnalyticVector s} (hv : NewtonVectorReal v) :
    newtonReflectVector v = v :=
  Prod.ext hv.1 (Prod.ext hv.2.1 hv.2.2)

private theorem newtonReflectVector_add {s : ℝ} (u v : NewtonAnalyticVector s) :
    newtonReflectVector (u+v) = newtonReflectVector u+newtonReflectVector v := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  simp only [newtonReflectVector,Prod.mk_add_mk,newtonReflect_add]

private theorem newtonReflectVector_mul {s : ℝ} (v : NewtonAnalyticVector s) (a : NewtonAnalytic s) :
    newtonReflectVector (newtonVectorLinMul v a) =
      newtonVectorLinMul (newtonReflectVector v) (newtonReflect a) := by
  change (newtonReflect (v.1*a),newtonReflect (v.2.1*a),newtonReflect (v.2.2*a)) = _
  simp only [newtonReflect_mul]
  rfl

private theorem newtonReflect_algebraMap {s : ℝ} (a : ℂ) :
    newtonReflect (algebraMap ℂ (NewtonAnalytic s) a) = algebraMap ℂ (NewtonAnalytic s) (conj a) := by
  simp only [Algebra.algebraMap_eq_smul_one,newtonReflect_smul,newtonReflect_one]

private theorem newtonAnalyticBasis_real (s : ℝ) :
    newtonReflectVector ((0,1,0):NewtonAnalyticVector s) = (0,1,0) :=
  newtonVectorReal_eq ⟨newtonReflect_zero s,newtonReflect_one s,newtonReflect_zero s⟩

theorem newtonEmbeddingDirection_reflect {s : ℝ} {t : NewtonAnalyticVector s}
    (ht : NewtonVectorReal t) {P a : NewtonAnalytic s} (hP : NewtonStripReal P)
    (ha : NewtonStripReal a) (p : NewtonDirections (NewtonAnalytic s)) :
    newtonEmbeddingDirection t P a (CoupledNewtonData.newtonReflectDirection p) =
      newtonReflectVector (newtonEmbeddingDirection t P a p) := by
  have hV : newtonReflectVector (0,P*a,a) = (0,P*a,a) :=
    newtonVectorReal_eq ⟨newtonReflect_zero s,newtonStripReal_mul hP ha,ha⟩
  change newtonVectorLinMul t (newtonReflect p.2.2.1) +
    newtonVectorLinMul (0,1,0) (newtonReflect p.1) +
    newtonVectorLinMul (0,P*a,a) (newtonReflect p.2.1) =
    newtonReflectVector (newtonVectorLinMul t p.2.2.1+newtonVectorLinMul (0,1,0) p.1+
      newtonVectorLinMul (0,P*a,a) p.2.1)
  simp only [newtonReflectVector_add,newtonReflectVector_mul,newtonVectorReal_eq ht,
    newtonAnalyticBasis_real,hV]

theorem newtonTangentDirection_reflect {R s : ℝ} (h : s < R) (α : ℝ) (v : NewtonAnalyticVector R) :
    newtonTangentDirection h α (newtonReflectVector v) =
      newtonReflectVector (newtonTangentDirection h α v) := by
  let K (f : NewtonAnalytic R) := newtonShiftAlg s α (newtonAnalyticDerivative h f)
  have hK (f : NewtonAnalytic R) : newtonReflect (K f) = K (newtonReflect f) := by
    dsimp only [K]
    rw [newtonReflect_shift,newtonReflect_derivative]
  change (K (newtonReflect v.1),K (newtonReflect v.2.1),K (newtonReflect v.2.2)) =
    (newtonReflect (K v.1),newtonReflect (K v.2.1),newtonReflect (K v.2.2))
  simp only [hK]

structure NewtonAmbientColumnTable.Real {s : ℝ} (T : NewtonAmbientColumnTable s) : Prop where
  phase : NewtonVectorReal T.statePhase
  fast : NewtonVectorReal T.stateFast
  slow : NewtonVectorReal T.stateSlow
  height : NewtonVectorReal T.height
  angle : NewtonVectorReal T.angle

theorem NewtonAdmissiblePath.Real.sampleHessian_real {R s : ℝ} {I : NewtonAdmissiblePath R}
    (hI : I.Real) (hs : s ≤ R) (w : NewtonParameterizedState) (hw : star w = w) :
    (I.sampleHessian hs w).Real := by
  have hc (v : NewtonParameterizedState) (hv : star v = v) :=
    newtonVectorReal_restrict hs (newton_real_second_column I.ambient hI.ambient hI.embedding
      hI.height hI.angle I.inTube v w hv hw I.secondLe)
  exact ⟨hc _ newtonBasis_star.1,hc _ newtonBasis_star.2.1,hc _ newtonBasis_star.2.2.1,
    hc _ newtonBasis_star.2.2.2.1,hc _ newtonBasis_star.2.2.2.2⟩

def newtonReflectPhysical {s : ℝ} (u : NewtonPhysicalVariation s) : NewtonPhysicalVariation s :=
  (newtonReflectVector u.1,conj u.2.1,conj u.2.2)

set_option maxHeartbeats 1000000 in
theorem newtonColumnResponse_reflect {R s : ℝ} (h : s ≤ R) {T : NewtonAmbientColumnTable s}
    (hT : T.Real) (p : NewtonPhysicalVariation R) :
    newtonColumnResponse h T (newtonReflectPhysical p) =
      newtonReflectVector (newtonColumnResponse h T p) := by
  let E (v : NewtonAnalyticVector R) (μ ν : ℂ) :=
    newtonVectorLinMul T.statePhase (newtonRestrict h v.1) +
    newtonVectorLinMul T.stateFast (newtonRestrict h v.2.1) +
    newtonVectorLinMul T.stateSlow (newtonRestrict h v.2.2) +
    newtonVectorLinMul T.height (algebraMap ℂ (NewtonAnalytic s) μ) +
    newtonVectorLinMul T.angle (algebraMap ℂ (NewtonAnalytic s) ν)
  change E (newtonReflectVector p.1) (conj p.2.1) (conj p.2.2) =
    newtonReflectVector (E p.1 p.2.1 p.2.2)
  dsimp only [E]
  simp only [newtonReflectVector_add,newtonReflectVector_mul,newtonReflect_algebraMap,
    newtonReflect_restrict,newtonVectorReal_eq hT.phase,newtonVectorReal_eq hT.fast,
    newtonVectorReal_eq hT.slow,newtonVectorReal_eq hT.height,newtonVectorReal_eq hT.angle]; rfl

private def newtonEntryValue {s : ℝ} (k a p dt da dp du : NewtonAnalytic s) : NewtonAnalytic s :=
  du-(k*a)*dp-(p*k)*(da-(k*a)*dt)

private theorem newtonEntryValue_reflect {s : ℝ} {k a p : NewtonAnalytic s}
    (hk : NewtonStripReal k) (ha : NewtonStripReal a) (hp : NewtonStripReal p)
    (dt da dp du : NewtonAnalytic s) :
    newtonEntryValue k a p (newtonReflect dt) (newtonReflect da) (newtonReflect dp) (newtonReflect du) =
      newtonReflect (newtonEntryValue k a p dt da dp du) := by
  unfold NewtonStripReal at *
  simp only [newtonEntryValue,newtonReflect_sub,newtonReflect_mul,hk,ha,hp]

private def newtonNormalValue {s : ℝ} (k : NewtonAnalytic s) (t f g dt df dg : NewtonAnalyticVector s) :
    NewtonBlockIncrement s :=
  (newtonEntryValue k t.2.1 f.1 dt.1 dt.2.1 df.1 df.2.1,
   newtonEntryValue k t.2.1 g.1 dt.1 dt.2.1 dg.1 dg.2.1,
   newtonEntryValue k t.2.2 f.1 dt.1 dt.2.2 df.1 df.2.2,
   newtonEntryValue k t.2.2 g.1 dt.1 dt.2.2 dg.1 dg.2.2)

private theorem newtonNormalValue_reflect {s : ℝ} {k : NewtonAnalytic s} {t f g : NewtonAnalyticVector s}
    (hk : NewtonStripReal k) (ht : NewtonVectorReal t) (hf : NewtonVectorReal f) (hg : NewtonVectorReal g)
    (dt df dg : NewtonAnalyticVector s) :
    newtonNormalValue k t f g (newtonReflectVector dt) (newtonReflectVector df) (newtonReflectVector dg) =
      newtonReflectBlock (newtonNormalValue k t f g dt df dg) := by
  simp only [newtonNormalValue,newtonReflectVector,newtonReflectBlock,
    newtonEntryValue_reflect hk ht.2.1 hf.1,newtonEntryValue_reflect hk ht.2.1 hg.1,
    newtonEntryValue_reflect hk ht.2.2 hf.1,newtonEntryValue_reflect hk ht.2.2 hg.1]

theorem newtonNormalPrediction_reflect {s : ℝ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {k : NewtonAnalytic s} {t f g : NewtonAnalyticVector s}
    (hk : NewtonStripReal k) (ht : NewtonVectorReal t) (hf : NewtonVectorReal f) (hg : NewtonVectorReal g)
    (dt df dg : V →ₗ[ℂ] NewtonAnalyticVector s) {x y : V}
    (hdt : dt y = newtonReflectVector (dt x)) (hdf : df y = newtonReflectVector (df x))
    (hdg : dg y = newtonReflectVector (dg x)) :
    newtonNormalPrediction k t f g dt df dg y =
      newtonReflectBlock (newtonNormalPrediction k t f g dt df dg x) := by
  change newtonNormalValue k t f g (dt y) (df y) (dg y) =
    newtonReflectBlock (newtonNormalValue k t f g (dt x) (df x) (dg x))
  rw [hdt,hdf,hdg,newtonNormalValue_reflect hk ht hf hg]

structure NewtonAmbientLogInputs.Real {R H α : ℝ} (I : NewtonAmbientLogInputs R H α) : Prop where
  frame : NewtonNormalReal I.F.N
  reciprocal : NewtonStripReal I.k
  tangent : NewtonVectorReal I.tangent
  fast : NewtonVectorReal I.fast
  slow : NewtonVectorReal I.slow
  tangentWide : NewtonVectorReal I.tangentWide
  slope : NewtonStripReal I.PWide
  scale : NewtonStripReal I.scaleWide
  fastTable : I.fastTable.Real
  slowTable : I.slowTable.Real

namespace NewtonAmbientLogInputs

open CoupledNewtonData

variable {R H α : ℝ} {I : NewtonAmbientLogInputs R H α}

private theorem embed_reflect (hI : I.Real) (p : NewtonDirections (NewtonAnalytic R)) :
    I.embed (newtonReflectDirection p) = newtonReflectVector (I.embed p) :=
  newtonEmbeddingDirection_reflect hI.tangentWide hI.slope hI.scale p

private theorem phys_reflect (hI : I.Real) (p : NewtonDirections (NewtonAnalytic R)) :
    I.phys (newtonReflectDirection p) = newtonReflectPhysical (I.phys p) :=
  Prod.ext (embed_reflect (I:=I) hI p) rfl

theorem prediction_reflect (hI : I.Real) (h : H < R) (p : NewtonDirections (NewtonAnalytic R)) :
    I.prediction h (newtonReflectDirection p) = newtonReflectBlock (I.prediction h p) := by
  apply newtonNormalPrediction_reflect hI.reciprocal hI.tangent hI.fast hI.slow
  · change newtonTangentDirection h α (I.embed (newtonReflectDirection p)) = _
    rw [embed_reflect (I:=I) hI,newtonTangentDirection_reflect]; rfl
  · change newtonColumnResponse h.le I.fastTable (I.phys (newtonReflectDirection p)) = _
    rw [phys_reflect (I:=I) hI,newtonColumnResponse_reflect h.le hI.fastTable]; rfl
  · change newtonColumnResponse h.le I.slowTable (I.phys (newtonReflectDirection p)) = _
    rw [phys_reflect (I:=I) hI,newtonColumnResponse_reflect h.le hI.slowTable]; rfl

theorem response_reflect (hI : I.Real) (h : H < R) (p : NewtonDirections (NewtonAnalytic R)) :
    I.response h (newtonReflectDirection p) = newtonReflect (I.response h p) := by
  change I.F.logBlockResponse (I.prediction h (newtonReflectDirection p)) =
    newtonReflect (I.F.logBlockResponse (I.prediction h p))
  rw [prediction_reflect (I:=I) hI,I.F.logBlockResponse_reflect hI.frame]

end NewtonAmbientLogInputs

namespace CoupledNewtonData.NewtonOldState

variable {R s α T H : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem logInputs_real (X : NewtonOldState I h α) (hI : I.Real)
    (hlog : NewtonStripReal X.scaleLog) (hT : T ≤ s) (hH : H ≤ s) :
    (X.logInputs hT hH).Real := by
  have hX := X.input_real hI hlog
  have hN := X.slowFrame_real hI
  exact ⟨⟨newtonStripReal_restrict hH hN.lam,newtonStripReal_restrict hH hN.b,
      newtonStripReal_restrict hH hN.c,newtonStripReal_restrict hH hN.a⟩,
    newtonStripReal_restrict hH hX.reciprocal,newtonVectorReal_restrict hH hX.raw.tangent,
    newtonVectorReal_restrict hH hX.raw.fast,newtonVectorReal_restrict hH hX.raw.slow,
    newtonVectorReal_restrict hT (newtonLiftTangent_real h hI.embedding),
    newtonStripReal_restrict hT hX.tilt,newtonStripReal_restrict hT (newtonStripReal_exp hlog),
    hI.sampleHessian_real _ _ newtonBasis_star.2.1,hI.sampleHessian_real _ _ newtonBasis_star.2.2.1⟩

theorem logResponse_reflect (X : NewtonOldState I h α) (hI : I.Real)
    (hlog : NewtonStripReal X.scaleLog) (hT : T ≤ s) (hH : H ≤ s) (hHT : H < T)
    (p : NewtonDirections (NewtonAnalytic T)) :
    (X.logInputs hT hH).response hHT (newtonReflectDirection p) =
      newtonReflect ((X.logInputs hT hH).response hHT p) :=
  NewtonAmbientLogInputs.response_reflect (X.logInputs_real hI hlog hT hH) hHT p

end CoupledNewtonData.NewtonOldState

#print axioms NewtonAdmissiblePath.Real.sampleHessian_real
#print axioms NewtonAmbientLogInputs.prediction_reflect
#print axioms NewtonAmbientLogInputs.response_reflect
#print axioms CoupledNewtonData.NewtonOldState.logResponse_reflect

end
end BasinCrisis
