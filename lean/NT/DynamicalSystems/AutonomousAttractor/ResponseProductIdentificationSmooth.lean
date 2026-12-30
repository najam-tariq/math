import NT.DynamicalSystems.AutonomousAttractor.ResponseProductTimeConjugacy

namespace AutonomousStrange.BaseProjective

open Function Filter Set IsManifold
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "M" => RoofClock.RoofSpace (C)
local notation "IRoof" => (𝓘(ℝ, VT))
local notation "IProduct" => (𝓘(ℝ,ℝ×V))
local notation "G" => productToRoof p β i hQ c hB hPulse hR
local notation "P" => signedProjection p β i hQ c (fun x => roof_mem_of_close hB (hR x))

/-- The smooth map to signed roof coordinates on each lifted phase band. -/
def productToSignedRoof (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) : VT :=
  let x := isoLiftBackward p β i z.1 z.2
  (x,passageTime (cosineRoof Q c x.1.2) z.1)

include hQ in
theorem productToSignedRoof_contDiff :
    ContDiff ℝ chartSmoothOrder (productToSignedRoof p β i Q c) := by
  have hx := isoLiftBackward_contDiff p β i
  have hr := (cosineRoof_smooth hQ c).comp hx.fst.snd
  exact hx.prodMk (passageTime_joint_smooth.comp (hr.prodMk contDiff_fst))

theorem productToRoof_unwrapped {s : ℝ} (hs : s∈Ico (0:ℝ) 1) (v : V) :
    G (passageProject (s,v))=P (productToSignedRoof p β i Q c (s,v)) := by
  have hv : (G (passageProject (s,v))).val=reduceClock (productToSignedRoof p β i Q c (s,v)) := by
    change (isotopyBackward p β i (unitPhase (s:UnitAddCircle)) (reduceSection v),
      clockAt p β i hQ c hB hPulse hR
        (isotopyBackward p β i (unitPhase (s:UnitAddCircle)) (reduceSection v))
        (unitPhase (s:UnitAddCircle))) = _
    rw [unitPhase_of_coe hs,← isoLiftBackward_projects,clockAt_apply,productRoof_reduce]
    rfl
  change G (passageProject (s,v))=(C).normalize (reduceClock (productToSignedRoof p β i Q c (s,v)))
  rw [← hv]
  exact (RoofClock.RoofSpace.ext ((C).move_zero _ (G (passageProject (s,v))).inRoof)).symm

theorem isoLiftBackward_collar_left {s : ℝ} (hs : s≤1/3) (v : V) :
    isoLiftBackward p β i s v=v := by
  have h := isoLiftBackward_forward p β i s v
  rwa [isoLiftForward_collar_left p β i hs] at h

theorem isoLiftBackward_collar_right {s : ℝ} (hs : (2/3:ℝ) ≤ s) (v : V) :
    isoLiftBackward p β i s v=(liftedSectionReturn p β i).symm v := by
  apply (liftedSectionReturn p β i).injective
  rw [Homeomorph.apply_symm_apply,← isoLiftForward_collar_right p β i hs]
  exact isoLiftForward_backward p β i s v

/-- Near phase zero, the normalized map is the same signed-height chart
on either side. The previous passage supplies the negative collar. -/
theorem productToRoof_seam {s : ℝ} (hs : s∈Ioo (-1/4:ℝ) (1/4)) (v : V) :
    G (passageProject (s,v))=P (v,s) := by
  by_cases h : 0 ≤ s
  · have hs' : s∈Ico (0:ℝ) 1 := ⟨h,hs.2.trans (by norm_num)⟩
    rw [productToRoof_unwrapped p β i hQ c hB hPulse hR hs']
    have hL : s≤1/3 := by linarith only [hs.2]
    unfold productToSignedRoof
    rw [isoLiftBackward_collar_left p β i hL]
    change P (v,passageTime (cosineRoof Q c v.1.2) s)=P (v,s)
    rw [passageTime_left _ hL]
  · have hN : s < 0 := lt_of_not_ge h
    have hs' : 1+s∈Ico (0:ℝ) 1 := ⟨by linarith only [hs.1],by linarith only [hN]⟩
    have hS : passageProject (s,v)=passageProject (1+s,v) := by
      refine Prod.ext rfl ?_
      change (s:UnitAddCircle)=((1+s:ℝ):UnitAddCircle)
      rw [AddCircle.coe_add]
      have hZ : ((1:ℝ):UnitAddCircle)=0 := by simpa only [Int.cast_one] using BaseSine.coe_int_circle 1
      rw [hZ,zero_add]
    rw [hS,productToRoof_unwrapped p β i hQ c hB hPulse hR hs']
    let w := (liftedSectionReturn p β i).symm v
    let R := cosineRoof Q c w.1.2
    have hHi : (2/3:ℝ)≤1+s := by linarith only [hs.1]
    have hLift : productToSignedRoof p β i Q c (1+s,v)=(w,R+s) := by
      unfold productToSignedRoof
      rw [isoLiftBackward_collar_right p β i hHi]
      change (w,passageTime R (1+s)) = (w,R+s)
      rw [passageTime_right _ hHi]
      refine Prod.ext rfl ?_
      change 1+s+(R-1)=R+s
      ring
    rw [hLift]
    change (C).normalize (reduceSection w,R+s)=(C).normalize (reduceSection v,s)
    apply ((C).normalize_eq_iff_branch _ _).mpr
    refine ⟨1,?_⟩
    apply Prod.ext
    · change (C).iterate 1 (reduceSection w)=reduceSection v
      have hm : (C).iterate 1 (reduceSection w)=sectionReturn p β i (reduceSection w) := by
        simp [RoofClock.iterate,productRoof,responseRoofClock,sectionHomeomorph]
      rw [hm,← liftedSectionReturn_projects]
      exact congrArg reduceSection ((liftedSectionReturn p β i).apply_symm_apply v)
    · change R+s+0-(C).height (reduceSection w) 1=s
      rw [RoofClock.height_one,productRoof_reduce]
      change R+s+0-R=s
      ring

theorem productToRoof_proj_smooth :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
    ContMDiff IProduct IRoof chartSmoothOrder (G ∘ passageProject) := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  have hP : ContMDiff IRoof IRoof chartSmoothOrder P :=
    signedProjection_contMDiff p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  intro z
  let n := ⌊z.1⌋
  have hShift (v : ℝ×V) : passageProject v=passageProject (v.1-(n:ℝ),v.2) := by
    refine Prod.ext rfl ?_
    change (v.1:UnitAddCircle)=((v.1-(n:ℝ):ℝ):UnitAddCircle)
    rw [AddCircle.coe_sub,BaseSine.coe_int_circle,sub_zero]
  by_cases h : z.1=(n:ℝ)
  · have hz : z.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) := by rw [h]; constructor <;> linarith
    have hN : ∀ᶠ v : ℝ×V in 𝓝 z, v.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hz)
    have hL : ContDiff ℝ chartSmoothOrder (fun v : ℝ×V => (v.2,v.1-(n:ℝ))) :=
      contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)
    apply (hP.contMDiffAt.comp z hL.contMDiff.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hN] with v hv
    change G (passageProject v)=P (v.2,v.1-(n:ℝ))
    rw [hShift v]
    exact productToRoof_seam p β i hQ c hB hPulse hR
      ⟨by linarith only [hv.1],by linarith only [hv.2]⟩ v.2
  · have hz : z.1∈Ioo (n:ℝ) ((n:ℝ)+1) :=
      ⟨lt_of_le_of_ne (Int.floor_le _) (Ne.symm h),Int.lt_floor_add_one _⟩
    have hN : ∀ᶠ v : ℝ×V in 𝓝 z, v.1∈Ioo (n:ℝ) ((n:ℝ)+1) :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hz)
    have hL : ContDiff ℝ chartSmoothOrder
        (fun v : ℝ×V => productToSignedRoof p β i Q c (v.1-(n:ℝ),v.2)) :=
      (productToSignedRoof_contDiff p β i hQ c).comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    apply (hP.contMDiffAt.comp z hL.contMDiff.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hN] with v hv
    change G (passageProject v)=P (productToSignedRoof p β i Q c (v.1-(n:ℝ),v.2))
    rw [hShift v]
    exact productToRoof_unwrapped p β i hQ c hB hPulse hR
      ⟨by linarith only [hv.1],by linarith only [hv.2]⟩ v.2

/-- Product coordinates recover the corresponding suspension point
smoothly, including exactly at the round phase seam. -/
theorem productToRoof_smooth :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
    letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
    ContMDiff IProduct IRoof chartSmoothOrder G := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  letI : ChartedSpace (ℝ×V) ProductPhaseSpace := productPhaseChartedSpace
  letI : IsManifold IProduct chartSmoothOrder ProductPhaseSpace := productPhase_isManifold
  intro z
  let v := productRepresentative z
  let e := (productChartInv v).symm
  have hz : z∈e.source := by
    change z∈passageProject '' Metric.ball v (1/4)
    exact ⟨v,Metric.mem_ball_self (by norm_num),productRepresentative_projects z⟩
  have heA : e ∈ maximalAtlas IProduct chartSmoothOrder ProductPhaseSpace :=
    subset_maximalAtlas ⟨v,rfl⟩
  have he := contMDiffAt_of_mem_maximalAtlas heA hz
  have h := (productToRoof_proj_smooth p β i hQ c hB hPulse hR).contMDiffAt.comp z he
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  change G w=G (passageProject (e w))
  exact congrArg G (e.left_inv hw).symm

#print axioms productToRoof_seam
#print axioms productToRoof_proj_smooth
#print axioms productToRoof_smooth

end
end AutonomousStrange.BaseProjective
