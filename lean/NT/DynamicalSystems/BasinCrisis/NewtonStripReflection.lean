import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticDerivative

namespace BasinCrisis

open Set
open scoped ComplexConjugate
noncomputable section

def newtonConjPoint (s : ℝ) : C(fourierStrip s, fourierStrip s) :=
  ⟨fun z => ⟨conj (z:ℂ),by
      change |(conj (z:ℂ)).im| < s
      rw [Complex.conj_im,abs_neg]
      exact z.property⟩,
    (Complex.conjCLE.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Schwarz reflection on bounded strip functions. Both the phase
and the value are conjugated. -/
def newtonStripReflect {s : ℝ} (f : StripFunction s) : StripFunction s :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => conj (f (newtonConjPoint s z)))
    (Complex.conjCLE.continuous.comp (f.continuous.comp (newtonConjPoint s).continuous))
    ‖f‖ (fun z => by rw [Complex.norm_conj]; exact f.norm_coe_le_norm _)

@[simp] theorem newtonStripReflect_eval {s : ℝ} (f : StripFunction s) (z : fourierStrip s) :
    newtonStripReflect f z = conj (f (newtonConjPoint s z)) := rfl

theorem newtonStripReflect_norm_le {s : ℝ} (f : StripFunction s) :
    ‖newtonStripReflect f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro z
  rw [newtonStripReflect_eval,Complex.norm_conj]
  exact f.norm_coe_le_norm _

theorem stripExtend_reflect {s : ℝ} (f : StripFunction s) :
    stripExtend (newtonStripReflect f) = conj ∘ stripExtend f ∘ conj := by
  classical
  funext z
  by_cases hz : z ∈ fourierStrip s
  · have hcz : conj z ∈ fourierStrip s := (newtonConjPoint s ⟨z,hz⟩).property
    rw [Function.comp_apply,Function.comp_apply,stripExtend_apply _ hz,stripExtend_apply _ hcz]
    rfl
  · have hcz : conj z ∉ fourierStrip s := by simpa [fourierStrip,Complex.conj_im] using hz
    simp only [Function.comp_apply,stripExtend,dif_neg hz,dif_neg hcz,map_zero]

theorem newtonStripReflect_holomorphic {s : ℝ} {f : StripFunction s} (hf : StripHolomorphic f) :
    StripHolomorphic (newtonStripReflect f) := by
  unfold StripHolomorphic
  rw [stripExtend_reflect]
  intro z hz
  have hc : conj z ∈ fourierStrip s := (newtonConjPoint s ⟨z,hz⟩).property
  have h := (hf.differentiableAt ((isOpen_fourierStrip s).mem_nhds hc)).conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableWithinAt

theorem newtonConjPoint_shift (s α : ℝ) (z : fourierStrip s) :
    newtonConjPoint s (stripTranslation s α z) = stripTranslation s α (newtonConjPoint s z) := by
  apply Subtype.ext
  change conj ((z:ℂ)+(α:ℂ)) = conj (z:ℂ)+(α:ℂ)
  rw [map_add,Complex.conj_ofReal]

def newtonReflect {s : ℝ} (f : NewtonAnalytic s) : NewtonAnalytic s :=
  ⟨newtonStripReflect f.val,newtonStripReflect_holomorphic f.property.1,fun z => by
    rw [newtonStripReflect_eval,newtonStripReflect_eval,newtonConjPoint_shift]
    exact congrArg conj (f.property.2 (newtonConjPoint s z))⟩

theorem newtonReflect_involutive (s : ℝ) : Function.Involutive (newtonReflect (s:=s)) := by
  intro f
  apply Subtype.ext
  ext z
  change conj (conj (f.val (newtonConjPoint s (newtonConjPoint s z)))) = f.val z
  have h : newtonConjPoint s (newtonConjPoint s z) = z := Subtype.ext (Complex.conj_conj _)
  rw [h,Complex.conj_conj]

theorem newtonReflect_norm {s : ℝ} (f : NewtonAnalytic s) : ‖(newtonReflect f).val‖ = ‖f.val‖ :=
  le_antisymm (newtonStripReflect_norm_le _) (by
    have h := newtonStripReflect_norm_le (newtonReflect f).val
    change ‖(newtonReflect (newtonReflect f)).val‖ ≤ _ at h
    rwa [newtonReflect_involutive s f] at h)

@[simp] theorem newtonReflect_zero (s : ℝ) : newtonReflect (0:NewtonAnalytic s) = 0 := by
  apply Subtype.ext
  ext z
  change conj (0:ℂ) = 0
  simp

@[simp] theorem newtonReflect_one (s : ℝ) : newtonReflect (1:NewtonAnalytic s) = 1 := by
  apply Subtype.ext
  ext z
  change conj (1:ℂ) = 1
  simp

@[simp] theorem newtonReflect_add {s : ℝ} (f g : NewtonAnalytic s) :
    newtonReflect (f+g) = newtonReflect f + newtonReflect g := by
  apply Subtype.ext
  ext z
  let w := newtonConjPoint s z
  change conj (f.val w+g.val w) = conj (f.val w)+conj (g.val w)
  rw [map_add]

@[simp] theorem newtonReflect_neg {s : ℝ} (f : NewtonAnalytic s) : newtonReflect (-f) = -newtonReflect f := by
  apply Subtype.ext
  ext z
  change conj (-f.val (newtonConjPoint s z)) = -conj (f.val (newtonConjPoint s z))
  rw [map_neg]

@[simp] theorem newtonReflect_sub {s : ℝ} (f g : NewtonAnalytic s) :
    newtonReflect (f-g) = newtonReflect f - newtonReflect g := by
  simp only [sub_eq_add_neg,newtonReflect_add,newtonReflect_neg]

@[simp] theorem newtonReflect_mul {s : ℝ} (f g : NewtonAnalytic s) :
    newtonReflect (f*g) = newtonReflect f * newtonReflect g := by
  apply Subtype.ext
  ext z
  let w := newtonConjPoint s z
  change conj (f.val w*g.val w) = conj (f.val w)*conj (g.val w)
  rw [map_mul]

@[simp] theorem newtonReflect_smul {s : ℝ} (a : ℂ) (f : NewtonAnalytic s) :
    newtonReflect (a • f) = conj a • newtonReflect f := by
  apply Subtype.ext
  ext z
  let w := newtonConjPoint s z
  change conj (a*f.val w) = conj a*conj (f.val w)
  rw [map_mul]

@[simp] theorem newtonReflect_restrict {R s : ℝ} (h : s ≤ R) (f : NewtonAnalytic R) :
    newtonReflect (newtonRestrict h f) = newtonRestrict h (newtonReflect f) := rfl

@[simp] theorem newtonReflect_shift {s : ℝ} (α : ℝ) (f : NewtonAnalytic s) :
    newtonReflect (newtonShiftAlg s α f) = newtonShiftAlg s α (newtonReflect f) := by
  apply Subtype.ext
  ext z
  change conj (f.val (stripTranslation s α (newtonConjPoint s z))) =
    conj (f.val (newtonConjPoint s (stripTranslation s α z)))
  rw [newtonConjPoint_shift]

@[simp] theorem newtonReflect_cohomology {s : ℝ} (α : ℝ) (f : NewtonAnalytic s) :
    newtonReflect (newtonCohomology s α f) = newtonCohomology s α (newtonReflect f) := by
  change newtonReflect (f-newtonShiftAlg s α f) = newtonReflect f-newtonShiftAlg s α (newtonReflect f)
  simp only [newtonReflect_sub,newtonReflect_shift]

theorem newtonReflect_derivative {R s : ℝ} (h : s < R) (f : NewtonAnalytic R) :
    newtonReflect (newtonAnalyticDerivative h f) = newtonAnalyticDerivative h (newtonReflect f) := by
  apply Subtype.ext
  ext z
  change conj (deriv (stripExtend f.val) (conj (z:ℂ))) =
    deriv (stripExtend (newtonStripReflect f.val)) (z:ℂ)
  rw [stripExtend_reflect,deriv_conj_conj]
  rfl

theorem newtonReflect_mean {s : ℝ} (hs : 0 < s) (f : NewtonAnalytic s) :
    newtonMean hs (newtonReflect f) = conj (newtonMean hs f) := by
  change stripMean hs (newtonStripReflect f.val) = conj (stripMean hs f.val)
  rw [stripMean_unfold,stripMean_unfold,stripExtend_reflect]
  change (∫ x : ℝ in 0..1, conj (stripExtend f.val (conj (x:ℂ)))) =
    conj (∫ x : ℝ in 0..1, stripExtend f.val (x:ℂ))
  simp only [Complex.conj_ofReal]
  exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    ((f.val.continuous.comp (stripRealPoint hs).continuous |>.intervalIntegrable 0 1).congr
      (fun x _ => (stripExtend_apply f.val (stripRealPoint hs x).property).symm))

def NewtonStripReal {s : ℝ} (f : NewtonAnalytic s) : Prop := newtonReflect f = f

theorem newtonStripReal_value {s : ℝ} (hs : 0 < s) {f : NewtonAnalytic s}
    (hf : NewtonStripReal f) (x : ℝ) : (f.val (stripRealPoint hs x)).im = 0 := by
  have h := congrArg (fun g : NewtonAnalytic s => g.val (stripRealPoint hs x)) hf
  have hz : newtonConjPoint s (stripRealPoint hs x) = stripRealPoint hs x :=
    Subtype.ext (Complex.conj_ofReal x)
  change conj (f.val (newtonConjPoint s (stripRealPoint hs x))) = f.val (stripRealPoint hs x) at h
  rw [hz] at h
  exact Complex.conj_eq_iff_im.mp h

#print axioms newtonReflect_involutive
#print axioms newtonReflect_norm
#print axioms newtonReflect_derivative
#print axioms newtonReflect_mean
#print axioms newtonStripReal_value

end
end BasinCrisis
