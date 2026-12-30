import NT.DynamicalSystems.AutonomousAttractor.ResponseProductDerivativeBounds

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology
noncomputable section

open ResponseTriangular

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "hRoof" => (fun x => roof_mem_of_close hB (hR x))
local notation "C" => productRoof p β i hQ c hB hR
local notation "P" => signedProjection p β i hQ c hRoof
local notation "G" => productToRoof p β i hQ c hB hPulse hR
local notation "F" => roofToProduct p β i hQ c hB hPulse hR
local notation "A" => signedRoofToProduct p β i Q c hB hPulse hR
local notation "T" => productTime p β i hQ c hB hPulse hR

/-- Exact fundamental roof coordinates of a point in the product cover. -/
def normalizedProductInput (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
    (Q : ℕ→ℕ) (c : ℝ) (z : ℝ×V) : VT :=
  productToSignedRoof p β i Q c (Int.fract z.1,z.2)

/-- Local input coordinates for the conjugacy, chosen so that the starting
height is a fundamental representative. The seam uses the signed collar. -/
theorem productInput_local_lift (z : ℝ×V) :
    ∃ L : (ℝ×V) → VT, ContDiffAt ℝ chartSmoothOrder L z ∧
      L z=normalizedProductInput p β i Q c z ∧
      (L z).2∈Ico 0 (cosineRoof Q c (L z).1.1.2) ∧
      ∀ᶠ w : ℝ×V in 𝓝 z, G (passageProject w)=P (L w) := by
  let n := ⌊z.1⌋
  have hShift (w : ℝ×V) : passageProject w=passageProject (w.1-(n:ℝ),w.2) := by
    refine Prod.ext rfl ?_
    change (w.1:UnitAddCircle)=((w.1-(n:ℝ):ℝ):UnitAddCircle)
    rw [AddCircle.coe_sub,BaseSine.coe_int_circle,sub_zero]
  by_cases hz : z.1=(n:ℝ)
  · let L (w : ℝ×V) := (w.2,w.1-(n:ℝ))
    have hs : z.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) := by rw [hz]; constructor <;> linarith
    refine ⟨L,(contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)).contDiffAt,?_,?_,?_⟩
    · have hf : Int.fract z.1=0 := sub_eq_zero.mpr hz
      change (z.2,z.1-(n:ℝ))=productToSignedRoof p β i Q c (Int.fract z.1,z.2)
      rw [hf,hz,sub_self]
      simp [productToSignedRoof,isoLiftBackward_collar_left p β i (by norm_num : (0:ℝ)≤1/3),
        passageTime_zero]
    · change z.1-(n:ℝ)∈Ico 0 (cosineRoof Q c z.2.1.2)
      rw [hz,sub_self]
      exact ⟨le_rfl,(by norm_num : (0:ℝ)<1/2).trans_le (hRoof z.2.1.2).1⟩
    · have hN : ∀ᶠ w : ℝ×V in 𝓝 z, w.1∈Ioo ((n:ℝ)-1/4) ((n:ℝ)+1/4) :=
        continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hs)
      filter_upwards [hN] with w hw
      rw [hShift]
      exact productToRoof_seam p β i hQ c hB hPulse hR
        ⟨by linarith only [hw.1],by linarith only [hw.2]⟩ w.2
  · let L (w : ℝ×V) := productToSignedRoof p β i Q c (w.1-(n:ℝ),w.2)
    have hs : z.1∈Ioo (n:ℝ) ((n:ℝ)+1) :=
      ⟨lt_of_le_of_ne (Int.floor_le _) (Ne.symm hz),Int.lt_floor_add_one _⟩
    have hL : ContDiff ℝ chartSmoothOrder L :=
      (productToSignedRoof_contDiff p β i hQ c).comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    refine ⟨L,hL.contDiffAt,rfl,?_,?_⟩
    · let x := isoLiftBackward p β i (z.1-(n:ℝ)) z.2
      have hm := passageTime_strictMono hB hPulse (hR x.1.2)
      change passageTime (cosineRoof Q c x.1.2) (z.1-(n:ℝ))∈Ico (0:ℝ) (cosineRoof Q c x.1.2)
      have h0 := hm.monotone (show 0≤z.1-(n:ℝ) by linarith only [hs.1])
      have h1 := hm (show z.1-(n:ℝ)<1 by linarith only [hs.2])
      rw [passageTime_zero] at h0
      rw [passageTime_one] at h1
      exact ⟨h0,h1⟩
    · have hN : ∀ᶠ w : ℝ×V in 𝓝 z, w.1∈Ioo (n:ℝ) ((n:ℝ)+1) :=
        continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hs)
      filter_upwards [hN] with w hw
      rw [hShift]
      exact productToRoof_unwrapped p β i hQ c hB hPulse hR ⟨by linarith only [hw.1],
        by linarith only [hw.2]⟩ w.2

theorem signedRoofToProduct_left_collar (w : VT) (hw : w.2≤1/3) :
    A w=(w.2,w.1) := by
  let R := cosineRoof Q c w.1.1.2
  let g := passageTimeHomeomorph hB hPulse (hR w.1.1.2)
  have he : g.symm w.2=w.2 := g.injective (by
    rw [g.apply_symm_apply]
    exact (passageTime_left R hw).symm)
  change passageLift p β i (g.symm w.2,w.1)=(w.2,w.1)
  rw [he,passageLift,isoLiftForward_collar_left p β i hw]

/-- The inverse conjugacy in the normalized roof height chart. The same
formula is a local lift also at the bottom seam, where it reduces to
the coordinate swap on a two-sided collar. -/
theorem roofOutput_local_lift (q : V) (s : ℝ)
    (hs : s∈Ico 0 (cosineRoof Q c q.1.2)) :
    ∀ᶠ w : VT in 𝓝 (q,s), F (P w)=passageProject (A w) := by
  rcases eq_or_lt_of_le hs.1 with he|hlt
  · have hN : ∀ᶠ w : VT in 𝓝 (q,s), w.2∈Ioo (-1/4:ℝ) (1/4) :=
      continuous_snd.continuousAt (isOpen_Ioo.mem_nhds (show s∈Ioo (-1/4:ℝ) (1/4) by
        rw [← he]; norm_num))
    filter_upwards [hN] with w hw
    rw [signedRoofToProduct_left_collar p β i c hB hPulse hR w (by linarith only [hw.2])]
    rw [← productToRoof_seam p β i hQ c hB hPulse hR hw w.1,roofToProduct_productToRoof]
  · have hL : ∀ᶠ w : VT in 𝓝 (q,s), 0<w.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds hlt)
    have hR' : Continuous (fun w : VT => cosineRoof Q c w.1.1.2) :=
      (cosineRoof_smooth hQ c).continuous.comp continuous_fst.fst.snd
    have hU : ∀ᶠ w : VT in 𝓝 (q,s), w.2<cosineRoof Q c w.1.1.2 :=
      continuous_snd.continuousAt.eventually_lt hR'.continuousAt hs.2
    filter_upwards [hL,hU] with w hl hu
    exact roofToProduct_normalize_of_passage p β i hQ c hB hPulse hR w.1 w.2 ⟨hl.le,hu⟩

theorem fixedClockLift_normalized (q : V) (s t : ℝ) (hAge : 0 ≤ s) (ht : 0 ≤ t) :
    let n := timeReturnCount p β i hQ c hRoof q s t
    let z := fixedClockLift p β i Q c q n t (q,s)
    z.2∈Ico 0 (cosineRoof Q c z.1.1.2) := by
  let n := timeReturnCount p β i hQ c hRoof q s t
  have hNonneg : 0≤(C).indexAt (reduceSection q) (s+t) :=
    indexAt_nonneg_of_time p β i hQ c hRoof q (s+t) (add_nonneg hAge ht)
  have he : (n:ℤ)=(C).indexAt (reduceSection q) (s+t) := Int.toNat_of_nonneg hNonneg
  have h := (C).indexAt_spec (reduceSection q) (s+t)
  rw [← he] at h
  have hRoof' := (C).branch_inRoof t (n:ℤ) (reduceClock (q,s)) h.1 h.2
  rw [(responseClock_branch_lift p β i hQ c hRoof q n t s).self_of_nhds] at hRoof'
  exact hRoof'

theorem signedTime_actual_fixedLift (q : V) (s t : ℝ) (n : ℕ) :
    ∀ᶠ w : VT in 𝓝 (q,s), (C).topologicalTime t (P w)=P (fixedClockLift p β i Q c q n t w) := by
  filter_upwards [responseClock_branch_lift p β i hQ c hRoof q n t s] with w hw
  apply RoofClock.RoofSpace.ext
  change (C).move t ((C).move 0 (reduceClock w))=(C).move 0 (reduceClock (fixedClockLift p β i Q c q n t w))
  rw [← RoofClock.move_add,zero_add,← hw,RoofClock.normalize_branch]

#print axioms productInput_local_lift
#print axioms roofOutput_local_lift
#print axioms fixedClockLift_normalized
#print axioms signedTime_actual_fixedLift

end
end AutonomousStrange.BaseProjective
