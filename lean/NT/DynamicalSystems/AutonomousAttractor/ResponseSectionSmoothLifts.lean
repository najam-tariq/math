import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofTopologicalCharts

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

abbrev chartSmoothOrder : WithTop ℕ∞ := (↑(⊤ : ℕ∞) : WithTop ℕ∞)

theorem unitVector_contDiff : ContDiff ℝ chartSmoothOrder unitVector := by
  have hx : ContDiff ℝ chartSmoothOrder (fun x : ℝ => Real.pi*x) := contDiff_const.mul contDiff_id
  have hc : ContDiff ℝ chartSmoothOrder (Complex.ofReal : ℝ→ℂ) := Complex.ofRealCLM.contDiff
  change ContDiff ℝ chartSmoothOrder (fun x : ℝ => Complex.exp (((Real.pi*x:ℝ):ℂ)*Complex.I))
  exact ((hc.comp hx).mul contDiff_const).cexp

theorem angularLift_contDiffAt (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ chartSmoothOrder (angularLift p θ n x) x := by
  have hCurve : ContDiff ℝ chartSmoothOrder (orbitCurve p θ n) := by
    simpa only [Function.comp_def,planeOrbitCLM_apply,orbitCurve] using
      (planeOrbitCLM p θ n).contDiff.comp unitVector_contDiff
  have hCenter : ContDiff ℝ chartSmoothOrder (centeredCurve p θ n x) := hCurve.div_const _
  have hr : ContDiffAt ℝ chartSmoothOrder (fun y => (centeredCurve p θ n x y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hCenter.contDiffAt
  have hi : ContDiffAt ℝ chartSmoothOrder (fun y => (centeredCurve p θ n x y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hCenter.contDiffAt
  have hr' : (centeredCurve p θ n x x).re ≠ 0 := by simp [centeredCurve_self]
  exact (Real.contDiff_arctan.contDiffAt.comp x (hi.div hr hr')).div_const _

theorem sineReal_contDiff : ContDiff ℝ chartSmoothOrder (fun x : ℝ => BaseSine.sine (x:UnitAddCircle)) := by
  simp only [BaseSine.sine_coe]
  fun_prop

/-- The earlier forward lift is smooth in a neighborhood of its center,
even if the projective output is at the seam of a standard angle chart. -/
theorem sectionLift_contDiffAt (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) :
    ContDiffAt ℝ chartSmoothOrder (sectionLift p β i q) q := by
  have hθ : ContDiff ℝ chartSmoothOrder (fun v : V => v.1.1) := contDiff_fst.fst
  have hφ : ContDiff ℝ chartSmoothOrder (fun v : V => v.1.2) := contDiff_fst.snd
  have hx : ContDiff ℝ chartSmoothOrder (fun v : V => v.2.1) := contDiff_snd.fst
  have hu : ContDiff ℝ chartSmoothOrder (fun v : V => v.2.2) := contDiff_snd.snd
  have hf := (angularLift_contDiffAt p (q.1.1:UnitAddCircle) 1 q.2.1).comp q hx.contDiffAt
  have hS : ContDiffAt ℝ chartSmoothOrder (fun v : V => BaseSine.sine (v.1.1:UnitAddCircle)) q :=
    (sineReal_contDiff.comp hθ).contDiffAt
  have hF : ContDiffAt ℝ chartSmoothOrder (fun v : V => forceLift i (v.1.1,v.2.1)) q :=
    ((responseChoiceForce_smooth i).comp (hθ.prodMk hx)).contDiffAt
  exact ((hθ.add contDiff_const).prodMk (hφ.add contDiff_const)).contDiffAt.prodMk
    (((contDiffAt_const.add hf).add (hS.sub contDiffAt_const)).prodMk
      ((contDiffAt_const.mul hu.contDiffAt).add hF))

def reciprocalPos (a : Pos) : Pos := ⟨a.1⁻¹,inv_pos.mpr a.2⟩

theorem stretchParameter_reciprocal (a : Pos) :
    stretchParameter (reciprocalPos a) = opposite (stretchParameter a) := by
  apply Subtype.ext
  change (1-(a.1⁻¹)^2)/(1+(a.1⁻¹)^2) = -((1-a.1^2)/(1+a.1^2))
  have ha : a.1≠0 := a.2.ne'
  have h1 : 1+a.1^2≠0 := by positivity
  have h2 : 1+(a.1⁻¹)^2≠0 := by positivity
  field_simp [ha,h1,h2]
  <;> ring

theorem stretch_inverse_point (a : Pos) (x : UnitAddCircle) :
    (stretch a).symm x=stretch (reciprocalPos a) x := by
  change phaseCircle.symm (mobius (opposite (stretchParameter a)) (phaseCircle x)) =
    phaseCircle.symm (mobius (stretchParameter (reciprocalPos a)) (phaseCircle x))
  rw [stretchParameter_reciprocal]

def pureStretchParam (a : Pos) : Parameter := (0,a,0)

theorem pureStretch_fiber (a : Pos) (y : UnitAddCircle) :
    iterFiber (pureStretchParam a) 0 1 y=stretch a y := by
  have hs : BaseSine.sine 0=0 := by
    simpa only [AddCircle.coe_zero,mul_zero,Real.sin_zero] using BaseSine.sine_coe 0
  unfold iterFiber
  rw [iterate_one]
  change stretch a y+(BaseSine.sine 0:UnitAddCircle)+((0:ℝ):UnitAddCircle)=stretch a y
  rw [hs,AddCircle.coe_zero,add_zero,add_zero]

/-- A local one-dimensional lift of a diagonal projective stretch. -/
def pureStretchLift (a : Pos) (x y : ℝ) : ℝ :=
  (AddCircle.equivIco 1 0 (stretch a (x:UnitAddCircle))).val+
    angularLift (pureStretchParam a) 0 1 x y

theorem pureStretchLift_contDiffAt (a : Pos) (x : ℝ) :
    ContDiffAt ℝ chartSmoothOrder (pureStretchLift a x) x :=
  contDiffAt_const.add (angularLift_contDiffAt (pureStretchParam a) 0 1 x)

theorem pureStretchLift_represents (a : Pos) (x : ℝ) :
    ∀ᶠ y : ℝ in 𝓝 x, ((pureStretchLift a x y:ℝ):UnitAddCircle)=stretch a (y:UnitAddCircle) := by
  have ht : (↑((AddCircle.equivIco 1 0 (stretch a (x:UnitAddCircle))).val):UnitAddCircle) =
      stretch a (x:UnitAddCircle) :=
    (AddCircle.equivIco 1 0).symm_apply_apply _
  filter_upwards [angularLift_represents (pureStretchParam a) 0 1 x] with y hy
  rw [pureStretchLift,AddCircle.coe_add,ht]
  simpa only [pureStretch_fiber] using hy.symm

def undoTheta (p : Parameter) (z : V) : ℝ := z.1.1-p.1

def undoFiberInput (p : Parameter) (z : V) : ℝ :=
  z.2.1-p.2.2-BaseSine.sine (undoTheta p z:UnitAddCircle)

def undoFiber (p : Parameter) (q z : V) : ℝ :=
  pureStretchLift (reciprocalPos p.2.1) (undoFiberInput p q) (undoFiberInput p z)

def sectionUndoLift (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q z : V) : V :=
  ((undoTheta p z,z.1.2-β),(undoFiber p q z,
    (z.2.2-forceLift i (undoTheta p z,undoFiber p q z))/responseChoiceRho i))

theorem undoTheta_contDiff (p : Parameter) : ContDiff ℝ chartSmoothOrder (undoTheta p) :=
  contDiff_fst.fst.sub contDiff_const

theorem undoFiberInput_contDiff (p : Parameter) : ContDiff ℝ chartSmoothOrder (undoFiberInput p) :=
  (contDiff_snd.fst.sub contDiff_const).sub (sineReal_contDiff.comp (undoTheta_contDiff p))

theorem undoFiber_contDiffAt (p : Parameter) (q : V) :
    ContDiffAt ℝ chartSmoothOrder (undoFiber p q) q :=
  (pureStretchLift_contDiffAt (reciprocalPos p.2.1) (undoFiberInput p q)).comp q
    (undoFiberInput_contDiff p).contDiffAt

theorem sectionUndoLift_contDiffAt (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) :
    ContDiffAt ℝ chartSmoothOrder (sectionUndoLift p β i q) q := by
  have ht := (undoTheta_contDiff p).contDiffAt (x := q)
  have hx := undoFiber_contDiffAt p q
  have hLift : ContDiff ℝ chartSmoothOrder (forceLift i) := responseChoiceForce_smooth i
  have hg : ContDiffAt ℝ chartSmoothOrder (fun z => forceLift i (undoTheta p z,undoFiber p q z)) q :=
    hLift.contDiffAt.comp q (ht.prodMk hx)
  exact (ht.prodMk (contDiffAt_fst.snd.sub contDiffAt_const)).prodMk
    (hx.prodMk ((contDiffAt_snd.snd.sub hg).div_const _))

@[simp] theorem undoTheta_coe (p : Parameter) (v : V) :
    (undoTheta p v : UnitAddCircle)=(v.1.1:UnitAddCircle)-(p.1:UnitAddCircle) := by
  rw [undoTheta,AddCircle.coe_sub]

theorem undoFiber_represents (p : Parameter) (q : V) :
    ∀ᶠ z : V in 𝓝 q, ((undoFiber p q z:ℝ):UnitAddCircle) =
      ((baseReturn p).symm ((z.1.1:UnitAddCircle),(z.2.1:UnitAddCircle))).2 := by
  have hh := (undoFiberInput_contDiff p).continuous.continuousAt (x := q)
  filter_upwards [hh.eventually
    (pureStretchLift_represents (reciprocalPos p.2.1) (undoFiberInput p q))] with z hz
  change ((pureStretchLift (reciprocalPos p.2.1) (undoFiberInput p q) (undoFiberInput p z):ℝ):UnitAddCircle) =
    (stretch p.2.1).symm ((z.2.1:UnitAddCircle)-(p.2.2:UnitAddCircle)-
      BaseSine.forcing ((z.1.1:UnitAddCircle)-(p.1:UnitAddCircle)))
  rw [hz,stretch_inverse_point,undoFiberInput,AddCircle.coe_sub,AddCircle.coe_sub,undoTheta_coe,BaseSine.forcing]

theorem sectionUndoLift_represents (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (q : V) :
    ∀ᶠ z : V in 𝓝 q, reduceSection (sectionUndoLift p β i q z) =
      sectionBackward p β i (reduceSection z) := by
  filter_upwards [undoFiber_represents p q] with z hz
  let f := (baseReturn p).symm ((z.1.1:UnitAddCircle),(z.2.1:UnitAddCircle))
  have ht : (undoTheta p z:UnitAddCircle)=f.1 := undoTheta_coe p z
  apply Prod.ext
  · apply Prod.ext
    · exact ht
    · change ((z.1.2-β:ℝ):UnitAddCircle)=(z.1.2:UnitAddCircle)-(β:UnitAddCircle)
      rw [AddCircle.coe_sub]
  · apply Prod.ext
    · exact hz
    · change (z.2.2-responseChoiceForce i (undoTheta p z:UnitAddCircle)
          (undoFiber p q z:UnitAddCircle))/responseChoiceRho i =
        (z.2.2-responseChoiceForce i f.1 f.2)/responseChoiceRho i
      rw [ht,hz]

#print axioms angularLift_contDiffAt
#print axioms sectionLift_contDiffAt
#print axioms sectionUndoLift_contDiffAt
#print axioms sectionUndoLift_represents

end
end AutonomousStrange.BaseProjective
