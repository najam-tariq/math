import NT.MathematicalPhysics.Aklt.CoherentLadder
import NT.MathematicalPhysics.Aklt.BoundaryPhase

open Complex MeasureTheory
open scoped ComplexConjugate BigOperators

namespace AKLT

/-- A fixed representative of the normalized spinor for each Bloch
direction. The south pole is handled separately. -/
noncomputable def sphereSpinor (n : Sphere) : Spinor :=
  if 0 < height01 n then
    ⟨Real.sqrt (height01 n),transverse n / Real.sqrt (height01 n)⟩
  else ⟨0,1⟩

theorem sphereSpinor_components (n : Sphere) :
    normSq (sphereSpinor n).u=height01 n ∧
      normSq (sphereSpinor n).v=1-height01 n ∧
      conj (sphereSpinor n).u*(sphereSpinor n).v=transverse n := by
  by_cases hp : 0 < height01 n
  · have hr : Real.sqrt (height01 n) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hc : (Real.sqrt (height01 n):ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    have hN : normSq (Real.sqrt (height01 n):ℂ) = height01 n := by
      rw [normSq_ofReal,Real.mul_self_sqrt hp.le]
    change _ ∧ _ ∧ _
    rw [sphereSpinor,if_pos hp]
    refine ⟨hN,?_,?_⟩
    · change normSq (transverse n/Real.sqrt (height01 n)) = _
      rw [normSq_div,hN,transverse_normSq,mul_div_cancel_left₀ _ hp.ne']
    · change conj (Real.sqrt (height01 n):ℂ)*(transverse n/Real.sqrt (height01 n))=_
      rw [Complex.conj_ofReal,mul_div_cancel₀ _ hc]
  · have hz : height01 n=0 := le_antisymm (le_of_not_gt hp) (height01_mem n).1
    have ht : transverse n=0 := by
      apply normSq_eq_zero.mp
      rw [transverse_normSq,hz,zero_mul]
    simp [sphereSpinor,hz,ht]

theorem sphereSpinor_mass (n : Sphere) : (sphereSpinor n).mass=1 := by
  obtain ⟨hu,hv,_⟩ := sphereSpinor_components n
  rw [Spinor.mass,hu,hv]
  ring

theorem sphereSpinor_bloch (n : Sphere) : (sphereSpinor n).bloch=direction n := by
  obtain ⟨hu,hv,hc⟩ := sphereSpinor_components n
  ext i
  fin_cases i
  · change 2*(conj (sphereSpinor n).u*(sphereSpinor n).v).re = sxCoord n
    rw [hc]
    simp [transverse,Complex.mul_re]
    ring
  · change 2*(conj (sphereSpinor n).u*(sphereSpinor n).v).im = syCoord n
    rw [hc]
    simp [transverse,Complex.mul_im]
    ring
  · change normSq (sphereSpinor n).u-normSq (sphereSpinor n).v=szCoord n
    rw [hu,hv,height01]
    ring

theorem continuous_transverse : Continuous transverse :=
  ((Complex.continuous_ofReal.comp continuous_sxCoord).add
    ((Complex.continuous_ofReal.comp continuous_syCoord).mul continuous_const)).div_const _

theorem measurable_sphereSpinor_u : Measurable (fun n => (sphereSpinor n).u) := by
  have h : MeasurableSet {n : Sphere | 0 < height01 n} :=
    measurableSet_lt measurable_const continuous_height01.measurable
  have he (n : Sphere) : (sphereSpinor n).u =
      if 0 < height01 n then (Real.sqrt (height01 n):ℂ) else 0 := by
    by_cases hn : 0 < height01 n <;> simp [sphereSpinor,hn]
  simp_rw [he]
  exact Measurable.ite h
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_height01)).measurable
    measurable_const

theorem measurable_sphereSpinor_v : Measurable (fun n => (sphereSpinor n).v) := by
  have h : MeasurableSet {n : Sphere | 0 < height01 n} :=
    measurableSet_lt measurable_const continuous_height01.measurable
  have he (n : Sphere) : (sphereSpinor n).v =
      if 0 < height01 n then transverse n / (Real.sqrt (height01 n):ℂ) else 1 := by
    by_cases hn : 0 < height01 n <;> simp [sphereSpinor,hn]
  simp_rw [he]
  exact Measurable.ite h
    (continuous_transverse.measurable.div
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_height01)).measurable)
    measurable_const

def conjugateSpinor (x : Spinor) : Spinor := ⟨conj x.u,conj x.v⟩

theorem conjugateSpinor_mass (x : Spinor) : (conjugateSpinor x).mass=x.mass := by
  simp [conjugateSpinor,Spinor.mass,normSq_conj]

/-- Complex conjugation of a spinor reflects only the y coordinate
of its Bloch direction. This tracks the bra/ket convention for
the physical spin symbols. -/
def reflectY (a : Vec3) : Vec3 := fun i => if i=1 then -a i else a i

theorem conjugateSpinor_bloch (x : Spinor) :
    (conjugateSpinor x).bloch=reflectY x.bloch := by
  have hh : conj (conjugateSpinor x).u*(conjugateSpinor x).v =
      conj (conj x.u*x.v) := by simp [conjugateSpinor,map_mul]
  funext i
  fin_cases i
  · change 2*(conj (conjugateSpinor x).u*(conjugateSpinor x).v).re =
      reflectY x.bloch 0
    rw [hh]
    simp [Spinor.bloch,reflectY]
  · change 2*(conj (conjugateSpinor x).u*(conjugateSpinor x).v).im =
      reflectY x.bloch 1
    rw [hh]
    simp [Spinor.bloch,reflectY,mul_neg]
    ring
  · simp [Spinor.bloch,conjugateSpinor,reflectY,normSq_conj]

theorem reflectY_dot (u v : Vec3) : dot (reflectY u) (reflectY v)=dot u v := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i=1 <;> simp [reflectY,h]

theorem reflectY_stagger (ε : ℝ) (u : Vec3) :
    reflectY (fun i => ε*u i)=fun i => ε*reflectY u i := by
  funext i
  by_cases h : i=1 <;> simp [reflectY,h,mul_neg]

#print axioms sphereSpinor_bloch
#print axioms measurable_sphereSpinor_u
#print axioms measurable_sphereSpinor_v
#print axioms conjugateSpinor_bloch

end AKLT
