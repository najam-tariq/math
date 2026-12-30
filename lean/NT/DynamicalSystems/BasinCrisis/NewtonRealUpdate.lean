import NT.DynamicalSystems.BasinCrisis.NewtonAmbientReflection
import NT.DynamicalSystems.BasinCrisis.NewtonRealCorrection
import NT.DynamicalSystems.BasinCrisis.NewtonSampledUpdate

namespace BasinCrisis

open scoped ComplexConjugate
noncomputable section

theorem newtonStripReal_add {s : ℝ} {f g : NewtonAnalytic s}
    (hf : NewtonStripReal f) (hg : NewtonStripReal g) : NewtonStripReal (f+g) := by
  unfold NewtonStripReal at *
  rw [newtonReflect_add,hf,hg]

theorem newtonStripReal_mul {s : ℝ} {f g : NewtonAnalytic s}
    (hf : NewtonStripReal f) (hg : NewtonStripReal g) : NewtonStripReal (f*g) := by
  unfold NewtonStripReal at *
  rw [newtonReflect_mul,hf,hg]

theorem newtonStripReal_restrict {R s : ℝ} (h : s ≤ R) {f : NewtonAnalytic R}
    (hf : NewtonStripReal f) : NewtonStripReal (newtonRestrict h f) := by
  unfold NewtonStripReal at *
  rw [newtonReflect_restrict,hf]

theorem newtonStripReal_exp {s : ℝ} {f : NewtonAnalytic s}
    (hf : NewtonStripReal f) : NewtonStripReal (newtonAnalyticExp f) := by
  unfold NewtonStripReal
  apply Subtype.ext
  ext z
  change conj ((newtonAnalyticExp f).val (newtonConjPoint s z)) = (newtonAnalyticExp f).val z
  rw [newtonAnalyticExp_eval,newtonAnalyticExp_eval,← Complex.exp_conj]
  exact congrArg Complex.exp (congrArg (fun g : NewtonAnalytic s => g.val z) hf)

theorem newtonLiftTangent_real {R s : ℝ} (h : s < R) {k : NewtonAnalyticVector R}
    (hk : NewtonVectorReal k) : NewtonVectorReal (newtonLiftTangent h k) := by
  have hD {f : NewtonAnalytic R} (hf : NewtonStripReal f) :
      NewtonStripReal (newtonAnalyticDerivative h f) := by
    unfold NewtonStripReal at *
    rw [newtonReflect_derivative,hf]
  exact ⟨newtonStripReal_add (newtonReflect_one s) (hD hk.1),hD hk.2.1,hD hk.2.2⟩

theorem newtonVectorReal_add {s : ℝ} {t u : NewtonAnalyticVector s}
    (ht : NewtonVectorReal t) (hu : NewtonVectorReal u) : NewtonVectorReal (t+u) :=
  ⟨newtonStripReal_add ht.1 hu.1,newtonStripReal_add ht.2.1 hu.2.1,
    newtonStripReal_add ht.2.2 hu.2.2⟩

theorem newtonVectorReal_restrict {R s : ℝ} (h : s ≤ R) {t : NewtonAnalyticVector R}
    (ht : NewtonVectorReal t) : NewtonVectorReal (newtonAnalyticVectorRestrict h t) :=
  ⟨newtonStripReal_restrict h ht.1,newtonStripReal_restrict h ht.2.1,
    newtonStripReal_restrict h ht.2.2⟩

namespace CoupledNewtonData

theorem newtonEmbeddingDirection_real {s : ℝ} {t : NewtonAnalyticVector s}
    (ht : NewtonVectorReal t) {P scale : NewtonAnalytic s}
    (hP : NewtonStripReal P) (hscale : NewtonStripReal scale)
    {p : NewtonDirections (NewtonAnalytic s)} (hp : NewtonDirectionReal p) :
    NewtonVectorReal (newtonEmbeddingDirection t P scale p) := by
  have hx : NewtonStripReal p.1 := congrArg Prod.fst hp
  have hy : NewtonStripReal p.2.1 := congrArg (fun q : NewtonDirections (NewtonAnalytic s) => q.2.1) hp
  have hz : NewtonStripReal p.2.2.1 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic s) => q.2.2.1) hp
  have hterm {f g j : NewtonAnalytic s} (hf : NewtonStripReal f)
      (hg : NewtonStripReal g) (hj : NewtonStripReal j) :
      NewtonStripReal (f*p.2.2.1 + g*p.1 + j*p.2.1) :=
    newtonStripReal_add (newtonStripReal_add (newtonStripReal_mul hf hz) (newtonStripReal_mul hg hx))
      (newtonStripReal_mul hj hy)
  exact ⟨hterm ht.1 (newtonReflect_zero s) (newtonReflect_zero s),
    hterm ht.2.1 (newtonReflect_one s) (newtonStripReal_mul hP hscale),
    hterm ht.2.2 (newtonReflect_zero s) hscale⟩

namespace NewtonOldState

variable {R s α T : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- A real correction of a real old frame gives a real updated physical path. -/
theorem correctedPath_star (X : NewtonOldState I h α) (hT : T ≤ s)
    (hk : NewtonVectorReal I.k) (hμ : conj I.μ = I.μ) (hν : conj I.ν = I.ν)
    (hP : NewtonStripReal X.slowFrame.P) (hlog : NewtonStripReal X.scaleLog)
    {p : NewtonDirections (NewtonAnalytic T)} (hp : NewtonDirectionReal p) (z : ℂ) :
    X.correctedPath hT p (conj z) = star (X.correctedPath hT p z) := by
  have hm : conj p.2.2.2.1 = p.2.2.2.1 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic T) => q.2.2.2.1) hp
  have hv : conj p.2.2.2.2 = p.2.2.2.2 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic T) => q.2.2.2.2) hp
  apply newtonLiftPath_star
  · exact newtonVectorReal_add (newtonVectorReal_restrict (hT.trans h.le) hk)
      (newtonEmbeddingDirection_real (newtonVectorReal_restrict hT (newtonLiftTangent_real h hk))
        (newtonStripReal_restrict hT hP) (newtonStripReal_restrict hT (newtonStripReal_exp hlog)) hp)
  · rw [map_add,hμ,hm]
  · rw [map_add,hν,hv]

theorem correctedScaleLog_real (X : NewtonOldState I h α) (hT : T ≤ s)
    (hlog : NewtonStripReal X.scaleLog) {η : NewtonAnalytic T} (hη : NewtonStripReal η) :
    NewtonStripReal (X.correctedScaleLog hT η) :=
  newtonStripReal_add (newtonStripReal_restrict hT hlog) hη

end NewtonOldState

#print axioms newtonEmbeddingDirection_real
#print axioms NewtonOldState.correctedPath_star
#print axioms NewtonOldState.correctedScaleLog_real

end CoupledNewtonData
end
end BasinCrisis
