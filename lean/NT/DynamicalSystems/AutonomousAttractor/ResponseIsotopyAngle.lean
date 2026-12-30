import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofSmoothTime
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace AutonomousStrange.BaseProjective

open Function Set
open scoped Topology
noncomputable section

/-- A smooth interpolation parameter constant on two endpoint collars. -/
def sectionCutoff (s : ℝ) : ℝ := Real.smoothTransition (3*s-1)

theorem sectionCutoff_smooth : ContDiff ℝ chartSmoothOrder sectionCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem sectionCutoff_mem (s : ℝ) : sectionCutoff s∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem sectionCutoff_left {s : ℝ} (h : s≤1/3) : sectionCutoff s=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

theorem sectionCutoff_right {s : ℝ} (h : (2/3:ℝ) ≤ s) : sectionCutoff s=1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

def phaseVector (x : ℝ) : ℂ := (phaseCircle (x:UnitAddCircle):ℂ)

theorem phaseVector_contDiff : ContDiff ℝ chartSmoothOrder phaseVector := by
  have he : phaseVector = fun x => unitVector (2*x) := by
    funext x
    rw [phaseVector,phaseCircle_exp,unitVector,show 2*Real.pi*x=Real.pi*(2*x) by ring]
  rw [he]
  exact unitVector_contDiff.comp (contDiff_const.mul contDiff_id)

def angleDen (t x : ℝ) : ℂ := (t:ℂ)*phaseVector x+1

theorem angleDen_re_pos {t : ℝ} (ht : |t|<1) (x : ℝ) : 0<(angleDen t x).re := by
  have hz : |(phaseVector x).re|≤1 := by
    simpa only [phaseVector,Circle.norm_coe] using Complex.abs_re_le_norm (phaseVector x)
  have hMul : |t*(phaseVector x).re|≤|t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  have hLow := (abs_le.mp (hMul.trans ht.le)).1
  have hLt := hMul.trans_lt ht
  have h := (abs_lt.mp hLt).1
  simp only [angleDen,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.one_re]
  linarith only [h]

/-- A global real lift of the Möbius angle map. The denominator of the
arctangent stays in the right half-plane for every real angle. -/
def mobiusAngle (t x : ℝ) : ℝ :=
  x-Real.arctan ((angleDen t x).im/(angleDen t x).re)/Real.pi

theorem phaseCircle_sub (x y : UnitAddCircle) :
    phaseCircle (x-y)=phaseCircle x/phaseCircle y := by
  apply eq_div_iff_mul_eq'.mpr
  rw [← phaseCircle_add,sub_add_cancel]

theorem mobiusAngle_projects (t : Small) (x : ℝ) :
    phaseCircle (mobiusAngle t.1 x:UnitAddCircle) = mobius t (phaseCircle (x:UnitAddCircle)) := by
  let z := phaseCircle (x:UnitAddCircle)
  let w := angleDen t.1 x
  have hwRe : 0<w.re := angleDen_re_pos t.2 x
  have hw : w≠0 := by
    intro h
    exact hwRe.ne' (by simp [h])
  have hArg := congrArg phaseCircle (circleLine_arctan hw hwRe.ne')
  rw [phaseCircle_line] at hArg
  change phaseCircle ((x-Real.arctan (w.im/w.re)/Real.pi:ℝ):UnitAddCircle)=mobius t z
  rw [AddCircle.coe_sub,phaseCircle_sub,← hArg]
  apply Subtype.ext
  rw [Circle.coe_div,coe_lineUnit,mobius_coe,mobiusValue,div_div_eq_mul_div]
  have hZ : (z:ℂ)*(starRingEnd ℂ (z:ℂ))=1 := by
    have h : ((Complex.normSq (z:ℂ):ℝ):ℂ)=(starRingEnd ℂ (z:ℂ))*(z:ℂ) :=
      Complex.normSq_eq_conj_mul_self
    rw [Circle.normSq_coe,Complex.ofReal_one,mul_comm] at h
    exact h.symm
  have hNum : (z:ℂ)*(starRingEnd ℂ w)=(z:ℂ)+(t.1:ℂ) := by
    change (z:ℂ)*(starRingEnd ℂ ((t.1:ℂ)*(z:ℂ)+1))=_
    rw [map_add,map_mul,map_one,Complex.conj_ofReal,mul_add,mul_one,
      mul_left_comm (z:ℂ),hZ,mul_one,add_comm]
  rw [hNum]
  rfl

/-- Smoothness of the lifted angle, also when the Möbius parameter varies
smoothly with the input. -/
theorem mobiusAngle_contDiff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T X : E→ℝ} (hT : ContDiff ℝ chartSmoothOrder T) (hX : ContDiff ℝ chartSmoothOrder X)
    (hBound : ∀ z, |T z|<1) :
    ContDiff ℝ chartSmoothOrder (fun z => mobiusAngle (T z) (X z)) := by
  have hReal : ContDiff ℝ chartSmoothOrder (Complex.ofReal : ℝ→ℂ) := Complex.ofRealCLM.contDiff
  have hW : ContDiff ℝ chartSmoothOrder (fun z => angleDen (T z) (X z)) :=
    ((hReal.comp hT).mul (phaseVector_contDiff.comp hX)).add contDiff_const
  have hIm : ContDiff ℝ chartSmoothOrder (fun z => (angleDen (T z) (X z)).im) :=
    Complex.imCLM.contDiff.comp hW
  have hRe : ContDiff ℝ chartSmoothOrder (fun z => (angleDen (T z) (X z)).re) :=
    Complex.reCLM.contDiff.comp hW
  exact hX.sub ((Real.contDiff_arctan.comp (hIm.div hRe (fun z =>
    (angleDen_re_pos (hBound z) (X z)).ne'))).div_const _)

#print axioms sectionCutoff_smooth
#print axioms mobiusAngle_projects
#print axioms mobiusAngle_contDiff_comp

end
end AutonomousStrange.BaseProjective
