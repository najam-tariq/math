import NT.DynamicalSystems.AutonomousAttractor.ResponseIsotopyRealInverse
import NT.DynamicalSystems.AutonomousAttractor.ResponsePassageClock
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

def passageVelocity (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (z : ℝ×V) : ℝ×V :=
  fderiv ℝ (passageLift p β i) (passageUnlift p β i z) ((1:ℝ),0)

def passageSpeed (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (Q : ℕ→ℕ) (c : ℝ)
    (z : ℝ×V) : ℝ :=
  1+sectionPulse z.1*(cosineRoof Q c (passageUnlift p β i z).2.1.2-1)

def passageVector (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (Q : ℕ→ℕ) (c : ℝ)
    (z : ℝ×V) : ℝ×V :=
  (passageSpeed p β i Q c z)⁻¹ • passageVelocity p β i z

theorem passageSpeed_pos (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) {Q : ℕ→ℕ} (c : ℝ)
    {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (z : ℝ×V) :
    0 < passageSpeed p β i Q c z :=
  (by norm_num : (0:ℝ)<1/2).trans_le
    (passageSpeed_bounds hB hPulse (hR (passageUnlift p β i z).2.1.2) z.1).1

theorem passageVector_contDiff (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ)
    {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) :
    ContDiff ℝ chartSmoothOrder (passageVector p β i Q c) := by
  have hLift : ContDiff ℝ (chartSmoothOrder+1) (passageLift p β i) := by
    simpa [chartSmoothOrder] using passageLift_contDiff p β i
  have hDeriv : ContDiff ℝ chartSmoothOrder (fderiv ℝ (passageLift p β i)) :=
    hLift.fderiv_right le_rfl
  have hv : ContDiff ℝ chartSmoothOrder (passageVelocity p β i) :=
    (hDeriv.comp (passageUnlift_contDiff p β i)).clm_apply contDiff_const
  have hφ : ContDiff ℝ chartSmoothOrder (fun z : ℝ×V => (passageUnlift p β i z).2.1.2) :=
    (passageUnlift_contDiff p β i).snd.fst.snd
  have hs : ContDiff ℝ chartSmoothOrder (passageSpeed p β i Q c) :=
    contDiff_const.add ((sectionPulse_smooth.comp contDiff_fst).mul
      (((cosineRoof_smooth hQ c).comp hφ).sub contDiff_const))
  exact (hs.inv fun z => (passageSpeed_pos p β i c hB hPulse hR z).ne').smul hv

theorem passageLift_hasDerivAt_phase (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (v : V) (s : ℝ) :
    HasDerivAt (fun t => passageLift p β i (t,v))
      (passageVelocity p β i (passageLift p β i (s,v))) s := by
  have h : HasDerivAt (fun t : ℝ => (t,v)) ((1:ℝ),0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s v)
  rw [passageVelocity,passageUnlift_lift]
  exact ((passageLift_contDiff p β i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h

theorem passageLift_collar_vel (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (v : V) (s : ℝ) (hs : s<1/3 ∨ (2/3:ℝ)<s) :
    passageVelocity p β i (passageLift p β i (s,v))=((1:ℝ),0) := by
  have he : ∀ᶠ t : ℝ in 𝓝 s, sectionCutoff t = sectionCutoff s := by
    rcases hs with hl|hr
    · filter_upwards [gt_mem_nhds hl] with t ht
      rw [sectionCutoff_left ht.le,sectionCutoff_left hl.le]
    · filter_upwards [lt_mem_nhds hr] with t ht
      rw [sectionCutoff_right ht.le,sectionCutoff_right hr.le]
  have hEq : (fun t => passageLift p β i (t,v)) =ᶠ[𝓝 s]
      (fun t : ℝ => (t,isoLiftForward p β i s v)) := by
    filter_upwards [he] with t ht
    simp only [passageLift,isoLiftForward,isoScale,isoParam,ht]
  have had : HasDerivAt (fun t : ℝ => (t,isoLiftForward p β i s v)) ((1:ℝ),0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
  exact (passageLift_hasDerivAt_phase p β i v s).unique (had.congr_of_eventuallyEq hEq)

theorem passageVector_collar (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) (h : z.1<1/3 ∨ (2/3:ℝ)<z.1) :
    passageVector p β i Q c z=((1:ℝ),0) := by
  have hz₁ : sectionPulse z.1=0 := h.elim sectionPulse_zero_left sectionPulse_zero_right
  have hv : passageVelocity p β i z=((1:ℝ),0) := by
    let v := (passageUnlift p β i z).2
    have he : passageLift p β i (z.1,v)=z := passageLift_unlift p β i z
    rw [← he]
    exact passageLift_collar_vel p β i v z.1 h
  simp only [passageVector,passageSpeed,hz₁,zero_mul,add_zero,inv_one,one_smul,hv]

/-- One passage parameterized by actual physical time via the verified
increasing scalar clock. The real phase is deliberately unwrapped. -/
def passageSolution (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (Q : ℕ→ℕ) (c : ℝ)
    {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) (t : ℝ) : ℝ×V :=
  passageLift p β i ((passageTimeHomeomorph hB hPulse (hR v.1.2)).symm t,v)

theorem passageSolution_deriv (p : Parameter) (β : ℝ) (i : SmoothResponseChoice) (Q : ℕ→ℕ)
    (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) (t : ℝ) :
    HasDerivAt (passageSolution p β i Q c hB hPulse hR v)
      (passageVector p β i Q c (passageSolution p β i Q c hB hPulse hR v t)) t := by
  let g := passageTimeHomeomorph hB hPulse (hR v.1.2)
  let s := g.symm t
  let R := cosineRoof Q c v.1.2
  let a := 1+sectionPulse s*(R-1)
  have ha : 0<a := (by norm_num : (0:ℝ)<1/2).trans_le
    (passageSpeed_bounds hB hPulse (hR v.1.2) s).1
  have hg : HasDerivAt (g.symm : ℝ→ℝ) a⁻¹ t := by
    apply HasDerivAt.of_local_left_inverse g.symm.continuous.continuousAt
      (passageTime_deriv R s) ha.ne'
    exact Eventually.of_forall g.apply_symm_apply
  have h := (passageLift_hasDerivAt_phase p β i v s).scomp t hg
  change HasDerivAt _ (passageVector p β i Q c (passageLift p β i (s,v))) t
  have he : passageSpeed p β i Q c (passageLift p β i (s,v)) = a := by
    unfold passageSpeed
    rw [passageUnlift_lift]
    rfl
  rw [passageVector,he]
  exact h

def passageProject (z : ℝ×V) : SectionState × UnitAddCircle :=
  (reduceSection z.2,(z.1:UnitAddCircle))

/-- A passage starts at the chosen section point and hits precisely the
original section return after the prescribed roof time. -/
theorem passageSolution_projected_endpoints (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) :
    passageProject (passageSolution p β i Q c hB hPulse hR v 0)=(reduceSection v,0) ∧
    passageProject (passageSolution p β i Q c hB hPulse hR v (cosineRoof Q c v.1.2)) =
      (sectionReturn p β i (reduceSection v),0) := by
  let R := cosineRoof Q c v.1.2
  let g := passageTimeHomeomorph hB hPulse (hR v.1.2)
  have h0 : g.symm 0=0 := g.injective (by rw [g.apply_symm_apply]; exact (passageTime_zero R).symm)
  have h1 : g.symm R=1 := g.injective (by rw [g.apply_symm_apply]; exact (passageTime_one R).symm)
  constructor
  · change (reduceSection (isoLiftForward p β i (g.symm 0) v), (g.symm 0:UnitAddCircle)) = _
    rw [h0,isoLiftForward_projects,AddCircle.coe_zero]
    exact Prod.ext (sectionIsotopy_left p β i (by norm_num : (0:ℝ)≤1/3) (reduceSection v)) rfl
  · change (reduceSection (isoLiftForward p β i (g.symm R) v), (g.symm R:UnitAddCircle)) = _
    rw [h1,isoLiftForward_projects]
    exact Prod.ext (sectionIsotopy_right p β i (by norm_num : (2/3:ℝ)≤1) (reduceSection v))
      (by simpa only [Int.cast_one] using BaseSine.coe_int_circle 1)

theorem passageSolution_no_early_section (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (v : V) (t : ℝ)
    (ht₀ : 0<t) (htR : t<cosineRoof Q c v.1.2) :
    (passageProject (passageSolution p β i Q c hB hPulse hR v t)).2≠0 := by
  let R := cosineRoof Q c v.1.2
  let g := passageTimeHomeomorph hB hPulse (hR v.1.2)
  have hm := passageTime_strictMono hB hPulse (hR v.1.2)
  have hg : passageTime R (g.symm t)=t := g.apply_symm_apply t
  have h0 : 0<g.symm t := hm.lt_iff_lt.mp (by rwa [passageTime_zero,hg])
  have h1 : g.symm t<1 := hm.lt_iff_lt.mp (by rwa [passageTime_one,hg])
  change ((g.symm t:ℝ):UnitAddCircle)≠0
  exact fun h => h0.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨h0.le,h1⟩).mp h)

#print axioms passageVector_contDiff
#print axioms passageVector_collar
#print axioms passageSolution_deriv
#print axioms passageSolution_projected_endpoints
#print axioms passageSolution_no_early_section

end
end AutonomousStrange.BaseProjective
