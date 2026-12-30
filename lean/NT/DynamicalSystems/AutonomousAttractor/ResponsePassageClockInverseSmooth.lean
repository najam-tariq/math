import NT.DynamicalSystems.AutonomousAttractor.ResponseProductIdentification
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

/-- Change the last real coordinate using the physical passage clock
while retaining the unwrapped section coordinates. -/
def heightCoordinates (Q : ℕ→ℕ) (c : ℝ) (z : VT) : VT :=
  (z.1,passageTime (cosineRoof Q c z.1.1.2) z.2)

def phaseCoordinates (Q : ℕ→ℕ) (c : ℝ) {B : ℝ}
    (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (z : VT) : VT :=
  (z.1,(passageTimeHomeomorph hB hPulse (hR z.1.1.2)).symm z.2)

@[simp] theorem height_phase_coordinates (Q : ℕ→ℕ) (c : ℝ) {B : ℝ}
    (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (z : VT) :
    heightCoordinates Q c (phaseCoordinates Q c hB hPulse hR z)=z := by
  refine Prod.ext rfl ?_
  exact (passageTimeHomeomorph hB hPulse (hR z.1.1.2)).apply_symm_apply _

@[simp] theorem phase_height_coordinates (Q : ℕ→ℕ) (c : ℝ) {B : ℝ}
    (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) (z : VT) :
    phaseCoordinates Q c hB hPulse hR (heightCoordinates Q c z)=z := by
  refine Prod.ext rfl ?_
  exact (passageTimeHomeomorph hB hPulse (hR z.1.1.2)).symm_apply_apply _

theorem heightCoordinates_contDiff {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) :
    ContDiff ℝ chartSmoothOrder (heightCoordinates Q c) :=
  contDiff_fst.prodMk (passageTime_joint_smooth.comp
    (((cosineRoof_smooth hQ c).comp contDiff_fst.fst.snd).prodMk contDiff_snd))

/-- Invertible triangular derivative of a change in the last coordinate. -/
def heightLinearEquiv (A : V→L[ℝ] ℝ) (a : ℝ) (ha : a≠0) : VT ≃L[ℝ] VT where
  toFun z := (z.1,A z.1+a*z.2)
  invFun z := (z.1,(z.2-A z.1)/a)
  left_inv z := by
    refine Prod.ext rfl ?_
    change (A z.1+a*z.2-A z.1)/a=z.2
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ ha]
  right_inv z := by
    refine Prod.ext rfl ?_
    change A z.1+a*((z.2-A z.1)/a)=z.2
    rw [mul_div_cancel₀ _ ha]
    ring
  map_add' x y := by
    refine Prod.ext rfl ?_
    change A (x.1+y.1)+a*(x.2+y.2)=(A x.1+a*x.2)+(A y.1+a*y.2)
    rw [map_add,mul_add]
    ring
  map_smul' r x := by
    refine Prod.ext rfl ?_
    change A (r • x.1)+a*(r*x.2)=r*(A x.1+a*x.2)
    rw [A.map_smul,smul_eq_mul]
    ring
  continuous_toFun := continuous_fst.prodMk
    ((A.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub (A.continuous.comp continuous_fst)).div_const a)

abbrev roofReal (Q : ℕ→ℕ) (c : ℝ) (v : V) := cosineRoof Q c v.1.2

theorem heightCoordinates_hasFDerivAt {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (z : VT)
    (hp : 1+sectionPulse z.2*(roofReal Q c z.1-1)≠0) :
    HasFDerivAt (heightCoordinates Q c)
      (heightLinearEquiv (sectionCutoff z.2 • fderiv ℝ (roofReal Q c) z.1)
        (1+sectionPulse z.2*(roofReal Q c z.1-1)) hp : VT→L[ℝ] VT) z := by
  let A := fderiv ℝ (roofReal Q c) z.1
  let F := ContinuousLinearMap.fst ℝ V ℝ
  let G := ContinuousLinearMap.snd ℝ V ℝ
  have hD : Differentiable ℝ (roofReal Q c) :=
    ((cosineRoof_smooth hQ c).comp contDiff_fst.snd).differentiable (by simp)
  have hRoof := ((hD z.1).hasFDerivAt.comp z F.hasFDerivAt).sub_const 1
  have hCut := ((sectionCutoff_smooth.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt).comp z
    G.hasFDerivAt
  have hc : (ContinuousLinearMap.toSpanSingleton ℝ (sectionPulse z.2)).comp G =
      sectionPulse z.2 • G := by
    apply ContinuousLinearMap.ext
    intro x
    simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
  rw [← show deriv sectionCutoff z.2=sectionPulse z.2 from rfl] at hc
  rw [hc] at hCut
  have hTail := G.hasFDerivAt.add (hCut.mul hRoof)
  have ht := (F.hasFDerivAt (x := z)).prodMk hTail
  have he :
      F.prod (G+(sectionCutoff z.2 • (A.comp F)+(roofReal Q c z.1-1) • (sectionPulse z.2 • G))) =
        (heightLinearEquiv (sectionCutoff z.2 • A) (1+sectionPulse z.2*(roofReal Q c z.1-1))
          hp : VT→L[ℝ] VT) := by
    apply ContinuousLinearMap.ext
    intro x
    refine Prod.ext rfl ?_
    change x.2+(sectionCutoff z.2*A x.1+
      (roofReal Q c z.1-1)*(sectionPulse z.2*x.2))=
      sectionCutoff z.2*A x.1+(1+sectionPulse z.2*(roofReal Q c z.1-1))*x.2
    ring
  have ht' : HasFDerivAt (heightCoordinates Q c)
      (F.prod (G+(sectionCutoff z.2 • (A.comp F)+(roofReal Q c z.1-1) • (sectionPulse z.2 • G)))) z := ht
  rwa [he] at ht'

/-- The physical passage clock has a jointly smooth inverse in the
section position and elapsed time. The derivative is triangular with
the strictly positive speed as its last diagonal entry. -/
theorem phaseCoordinates_contDiff {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ}
    (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
    (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹) :
    ContDiff ℝ chartSmoothOrder (phaseCoordinates Q c hB hPulse hR) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let f := heightCoordinates Q c
  let g := phaseCoordinates Q c hB hPulse hR
  let x := g z
  have hz : f x=z := height_phase_coordinates Q c hB hPulse hR z
  have hf : ContDiffAt ℝ chartSmoothOrder f x :=
    (heightCoordinates_contDiff hQ c).contDiffAt
  have hp : 0 < 1+sectionPulse x.2*(roofReal Q c x.1-1) :=
    (by norm_num : (0:ℝ)<1/2).trans_le (passageSpeed_bounds hB hPulse (hR x.1.1.2) x.2).1
  have hD := heightCoordinates_hasFDerivAt hQ c x hp.ne'
  have hn : chartSmoothOrder≠0 := by simp [chartSmoothOrder]
  let e := hf.toOpenPartialHomeomorph f hD hn
  have ht : z∈e.target := hz ▸ hf.image_mem_toOpenPartialHomeomorph_target hD hn
  have hInv : ContDiffAt ℝ chartSmoothOrder e.symm (f x) := hf.to_localInverse hD hn
  rw [hz] at hInv
  apply hInv.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with w hw
  apply (Function.LeftInverse.injective (phase_height_coordinates Q c hB hPulse hR))
  exact (height_phase_coordinates Q c hB hPulse hR w).trans (e.right_inv hw).symm

#print axioms heightCoordinates_hasFDerivAt
#print axioms phaseCoordinates_contDiff

end
end AutonomousStrange.BaseProjective
