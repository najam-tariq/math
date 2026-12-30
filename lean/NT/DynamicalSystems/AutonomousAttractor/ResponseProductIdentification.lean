import NT.DynamicalSystems.AutonomousAttractor.ResponseCompleteProductFlow

namespace AutonomousStrange.BaseProjective

open Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

def unitPhase (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x).val

theorem unitPhase_mem (x : UnitAddCircle) : unitPhase x∈Ico (0:ℝ) 1 := by
  simpa only [unitPhase,zero_add] using (AddCircle.equivIco 1 0 x).property

@[simp] theorem unitPhase_coe (x : UnitAddCircle) : (unitPhase x:UnitAddCircle)=x :=
  (AddCircle.equivIco 1 0).symm_apply_apply x

theorem unitPhase_of_coe {s : ℝ} (hs : s∈Ico (0:ℝ) 1) : unitPhase (s:UnitAddCircle)=s := by
  have hI (x : ℝ) (hx : x∈Ico 0 (1:ℝ)) : x∈Ico 0 (0+1:ℝ) := by simpa only [zero_add] using hx
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ))
    (hI _ (unitPhase_mem _)) (hI _ hs)).mp
  exact unitPhase_coe _

theorem coe_fract_eq (s : ℝ) : ((Int.fract s:ℝ):UnitAddCircle)=(s:UnitAddCircle) := by
  rw [Int.fract,AddCircle.coe_sub,BaseSine.coe_int_circle,sub_zero]

theorem unitPhase_eq_fract (s : ℝ) : unitPhase (s:UnitAddCircle)=Int.fract s := by
  rw [← coe_fract_eq s]
  exact unitPhase_of_coe ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem roof_mem_of_close {B R : ℝ} (hB : 0≤B) (hR : |R-1|≤(2*(B+1))⁻¹) :
    R∈Icc (1/2:ℝ) (3/2) := by
  have hi : (2*(B+1))⁻¹≤1/2 := by
    rw [← one_div,div_le_iff₀ (by positivity : (0:ℝ)<2*(B+1))]
    nlinarith only [hB]
  obtain ⟨hL,hU⟩ := abs_le.mp (hR.trans hi)
  exact ⟨by linarith only [hL],by linarith only [hU]⟩

section
variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

abbrev productRoof : RoofClock SectionState :=
  responseRoofClock p β i hQ c (fun x => roof_mem_of_close hB (hR x))

local notation "C" => productRoof p β i hQ c hB hR
local notation "M" => RoofClock.RoofSpace (C)

theorem productRoof_value (z : SectionState) : (C).roof z = cosineRoof Q c (unitPhase z.1.2) := by
  change circleRoof Q c z.1.2 = _
  rw [← circleRoof_coe,unitPhase_coe]

theorem productRoof_close (z : SectionState) : |(C).roof z-1|≤(2*(B+1))⁻¹ := by
  rw [productRoof_value]
  exact hR _

def clockAt (z : SectionState) : ℝ ≃ₜ ℝ :=
  passageTimeHomeomorph hB hPulse (productRoof_close p β i hQ c hB hR z)

theorem clockAt_apply (z : SectionState) (s : ℝ) :
    clockAt p β i hQ c hB hPulse hR z s = passageTime ((C).roof z) s := rfl

theorem clockAt_zero (z : SectionState) : clockAt p β i hQ c hB hPulse hR z 0=0 :=
  passageTime_zero _

theorem clockAt_one (z : SectionState) : clockAt p β i hQ c hB hPulse hR z 1=(C).roof z :=
  passageTime_one _

theorem clockAt_strictMono (z : SectionState) : StrictMono (clockAt p β i hQ c hB hPulse hR z) :=
  passageTime_strictMono hB hPulse (productRoof_close p β i hQ c hB hR z)

theorem clockAt_symm_mem {z : SectionState} {t : ℝ}
    (ht : 0≤t ∧ t<(C).roof z) :
    (clockAt p β i hQ c hB hPulse hR z).symm t∈Ico (0:ℝ) 1 := by
  let g := clockAt p β i hQ c hB hPulse hR z
  have gm := clockAt_strictMono p β i hQ c hB hPulse hR z
  constructor
  · apply gm.le_iff_le.mp
    change g 0 ≤ g (g.symm t)
    rw [g.apply_symm_apply,clockAt_zero]
    exact ht.1
  · apply gm.lt_iff_lt.mp
    change g (g.symm t)<g 1
    rw [g.apply_symm_apply,clockAt_one]
    exact ht.2

/-- The product coordinates obtained from the normalized roof point. -/
def roofToProduct (x : M) : ProductPhaseSpace :=
  let s := (clockAt p β i hQ c hB hPulse hR x.val.1).symm x.val.2
  (isotopyForward p β i s x.val.1,(s:UnitAddCircle))

/-- Recover the original section coordinate before applying the clock. -/
def productToRoof (z : ProductPhaseSpace) : M :=
  let s := unitPhase z.2
  let x := isotopyBackward p β i s z.1
  ⟨(x,clockAt p β i hQ c hB hPulse hR x s), by
    have hm := clockAt_strictMono p β i hQ c hB hPulse hR x
    obtain ⟨hl,hu⟩ := unitPhase_mem z.2
    refine ⟨?_,?_⟩
    · have h := hm.monotone hl
      rwa [clockAt_zero] at h
    · have h := hm hu
      rwa [clockAt_one] at h⟩

theorem productToRoof_roofToProduct (x : M) :
    productToRoof p β i hQ c hB hPulse hR (roofToProduct p β i hQ c hB hPulse hR x)=x := by
  let g := clockAt p β i hQ c hB hPulse hR x.val.1
  let s := g.symm x.val.2
  have hs := clockAt_symm_mem p β i hQ c hB hPulse hR x.inRoof
  apply RoofClock.RoofSpace.ext
  change (isotopyBackward p β i (unitPhase (s:UnitAddCircle)) (isotopyForward p β i s x.val.1),
    clockAt p β i hQ c hB hPulse hR
      (isotopyBackward p β i (unitPhase (s:UnitAddCircle)) (isotopyForward p β i s x.val.1))
      (unitPhase (s:UnitAddCircle))) = x.val
  rw [unitPhase_of_coe hs,isotopyBackward_forward]
  exact Prod.ext rfl (g.apply_symm_apply x.val.2)

theorem roofToProduct_productToRoof (z : ProductPhaseSpace) :
    roofToProduct p β i hQ c hB hPulse hR (productToRoof p β i hQ c hB hPulse hR z)=z := by
  let s := unitPhase z.2
  let x := isotopyBackward p β i s z.1
  let g := clockAt p β i hQ c hB hPulse hR x
  change (isotopyForward p β i (g.symm (g s)) x,(g.symm (g s):UnitAddCircle)) = z
  rw [g.symm_apply_apply]
  exact Prod.ext (isotopyForward_backward p β i s z.1) (unitPhase_coe z.2)

/-- The product and the full response suspension have the same points
under the collared passage construction. -/
def responseProductEquiv : M ≃ ProductPhaseSpace where
  toFun := roofToProduct p β i hQ c hB hPulse hR
  invFun := productToRoof p β i hQ c hB hPulse hR
  left_inv := productToRoof_roofToProduct p β i hQ c hB hPulse hR
  right_inv := roofToProduct_productToRoof p β i hQ c hB hPulse hR

end

#print axioms productToRoof_roofToProduct
#print axioms roofToProduct_productToRoof
#print axioms responseProductEquiv

end
end AutonomousStrange.BaseProjective
