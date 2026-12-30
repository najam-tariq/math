import NT.DynamicalSystems.BasinCrisis.CentreBasinConnection

namespace BasinCrisis

open Set Function Filter
open scoped Topology
noncomputable section

theorem quotient_axis_rotation {L : LiftState→LiftState} {degree : ℤ}
    (hL : ExactPhysicalDeck L degree) (α : ℝ)
    (hRot : ∀ θ : ℝ, L (0,θ,0)=(0,θ+α,0)) (θ : Circle) :
    quotientPhysicalLift L (contact θ)=contact (θ+(α:Circle)) := by
  obtain ⟨t,_,ht⟩ := AddCircle.eq_coe_Ico θ
  have he : liftProjection (0,t,0)=contact θ := by
    change (((0:ℝ):Circle),(t:Circle),0)=(0,θ,0)
    rw [AddCircle.coe_zero,ht]
  rw [←he,←quotientPhysicalLift_semiconj hL,hRot]
  change (((0:ℝ):Circle),((t+α:ℝ):Circle),0)=(0,θ+(α:Circle),0)
  rw [AddCircle.coe_zero,AddCircle.coe_add,ht]

theorem quotient_axis_circle_image {L : LiftState→LiftState} {degree : ℤ}
    (hL : ExactPhysicalDeck L degree) (α : ℝ) (hRot : ∀ θ : ℝ, L (0,θ,0)=(0,θ+α,0)) :
    quotientPhysicalLift L '' range contact=range contact := by
  ext p
  constructor
  · rintro ⟨q,⟨θ,rfl⟩,rfl⟩
    rw [quotient_axis_rotation hL α hRot]
    exact mem_range_self _
  · rintro ⟨θ,rfl⟩
    refine ⟨contact (θ-(α:Circle)),mem_range_self _,?_⟩
    rw [quotient_axis_rotation hL α hRot,sub_add_cancel]

theorem movingCritical_zero_preimage
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree) {l : ℝ→ℝ}
    (hl : Periodic l 1)
    (hTrap : ∀ x θ w, w∈Icc 0 highTop →
      shiftedFeedbackHeight L (movingBarrierGraph l) x θ w∈Ico 0 highTop ∧
      (shiftedFeedbackHeight L (movingBarrierGraph l) x θ w=0 ↔
        (∃ j : ℤ, x=(j:ℝ)) ∧ w=0))
    (p : State) (hp : p∈movingUpperBand l)
    (hzero : (movingBarrierShiftQuotient l (quotientPhysicalLift L p)).2.2=0) :
    p∈range contact := by
  obtain ⟨⟨x,θ,z⟩,he⟩ := liftProjection_openQuotient.surjective (movingBarrierShiftQuotient l p)
  have hInv : movingBarrierUnshiftQuotient l (liftProjection (x,θ,z))=p := by
    rw [he,movingBarrierQuotient_right hl p]
  have hz : z∈Icc 0 highTop := by
    change (liftProjection (x,θ,z)).2.2∈Icc 0 highTop
    rw [he]
    exact hp
  have h := movingBarrierQuotient_output_height hL hl x θ z
  rw [hInv,hzero] at h
  obtain ⟨⟨j,rfl⟩,rfl⟩ := (hTrap x θ z hz).2.mp h.symm
  have e : liftProjection ((j:ℝ),θ,0)=contact (θ:Circle) := by
    have h' := liftProjection_add_deck (0,θ,0) j 0
    simpa [deckTranslation,liftProjection,contact,Prod.mk_add_mk,AddCircle.coe_zero] using h'
  rw [e,show contact (θ:Circle)=(0,(θ:Circle),0) from rfl,movingBarrierUnshift_axis hl] at hInv
  exact ⟨(θ:Circle),hInv⟩

/-- Exact critical contact both as the lower edge of the maximal
trapping core and as its intersection with the upper entry
basin frontier. The low-side points can be taken on every
phase of the genuine centre sheet. -/
theorem critical_moving_quotient_contact_and_frontier
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    (hc : Continuous L) (α : ℝ) (hRot : ∀ θ : ℝ, L (0,θ,0)=(0,θ+α,0))
    {r d κ : ℝ} (hr : 0<r) (M : PostcriticalOuterMargins L r d)
    (hd : 0<d) (hκ : 0<κ)
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (hInner : ∀ θ z : ℝ, z∈Icc lowTop 2 → |z|≤r → (L (0,θ,z)).2.2≤z-κ*z^2)
    {l : ℝ→ℝ} (hl : Periodic l 1) (hls : ContDiff ℝ 2 l)
    (hℓ : ∀ θ, |l θ|≤1/2)
    (hTrap : ∀ x θ w, w∈Icc 0 highTop →
      shiftedFeedbackHeight L (movingBarrierGraph l) x θ w∈Ico 0 highTop ∧
      (shiftedFeedbackHeight L (movingBarrierGraph l) x θ w=0 ↔
        (∃ j : ℤ, x=(j:ℝ)) ∧ w=0)) :
    let F := quotientPhysicalLift L
    let B := movingUpperBand l
    let height := fun p : State => (movingBarrierShiftQuotient l p).2.2
    trapCore F B ∩ {p | height p=0}=range contact ∧
      trapCore F B ∩ frontier (Enters F B)=range contact := by
  dsimp only
  let F := quotientPhysicalLift L
  let B := movingUpperBand l
  let U := movingUpperOpen l
  let H := Enters F B
  have hf := quotientPhysicalLift_continuous hc hL
  have hB := movingUpperBand_compact hl hls
  have hIn : MapsTo F B B :=
    movingUpperBand_map_of_height hL hl (fun x θ z hz => Ico_subset_Icc_self (hTrap x θ z hz).1)
  have hAllTop : MapsTo F B {p | (movingBarrierShiftQuotient l p).2.2∈Ico 0 highTop} :=
    movingUpperBand_map_of_height hL hl (fun x θ z hz => (hTrap x θ z hz).1)
  have hLow : MapsTo F lowBand lowBand :=
    (postcritical_outer_margins_descend (quotientPhysicalLift_semiconj hL) M).2.2.1
  have hSub : range contact⊆B := by
    rintro p ⟨θ,rfl⟩
    change movingBarrierShiftQuotient l (0,θ,0)∈upperBand
    rw [movingBarrierShift_axis hl]
    change (0:ℝ)∈Icc 0 highTop
    constructor <;> norm_num
  have hcz : ∀ p∈range contact, (movingBarrierShiftQuotient l p).2.2=0 := by
    rintro p ⟨θ,rfl⟩
    change (movingBarrierShiftQuotient l (0,θ,0)).2.2=0
    rw [movingBarrierShift_axis hl]
  have h0 := movingCritical_zero_preimage hL hl hTrap
  have hCore := exact_core_contact hf hB hIn hSub hcz (quotient_axis_circle_image hL α hRot) h0
  have hDis : Disjoint B lowBand := by
    apply disjoint_left.mpr
    intro p hp hpl
    obtain ⟨⟨x,θ,z⟩,rfl⟩ := liftProjection_openQuotient.surjective p
    have hh := quotientPhysicalLift_semiconj (movingBarrierShift_exactDeck hl) (x,θ,z)
    have hp₀ : 0≤(movingBarrierShiftQuotient l (liftProjection (x,θ,z))).2.2 := hp.1
    change liftProjection (barrierShift (movingBarrierGraph l) (x,θ,z))=
      movingBarrierShiftQuotient l (liftProjection (x,θ,z)) at hh
    rw [←hh] at hp₀
    change 0≤z-movingBarrierGraph l (x,θ) at hp₀
    have hgraph : |movingBarrierGraph l (x,θ)|≤1/2 := by
      rw [movingBarrierGraph,abs_mul]
      exact (mul_le_mul (movingBarrierProfile_abs_global _) (hℓ θ) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hzl : z≤lowTop := hpl.2
    norm_num [lowTop] at hzl
    linarith only [hp₀,hzl,(abs_le.mp hgraph).1]
  refine ⟨hCore,?_⟩
  ext p
  constructor
  · rintro ⟨hp,hfront⟩
    by_contra hNot
    have hbt := hAllTop (trapCore_subset F B hp)
    have hz : 0<(movingBarrierShiftQuotient l (F p)).2.2 :=
      lt_of_le_of_ne hbt.1 (Ne.symm (fun e => hNot (h0 p (trapCore_subset F B hp) e)))
    have hU : F p∈U := ⟨hz,hbt.2⟩
    have hOpen : IsOpen (F ⁻¹' U) := (movingUpperOpen_isOpen hl hls).preimage hf
    have hEntry : F ⁻¹' U⊆H := fun q hq => ⟨1, (movingUpperOpen_subset l) (by simpa using hq)⟩
    exact hfront.2 ((interior_maximal hEntry hOpen) hU)
  · rintro ⟨θ,rfl⟩
    have hC : contact θ∈range contact := mem_range_self _
    have hCore' : contact θ∈trapCore F B := ((hCore.symm ▸ hC) :
      contact θ∈trapCore F B ∩ {p | (movingBarrierShiftQuotient l p).2.2=0}).1
    refine ⟨hCore',?_⟩
    let γ (n : ℕ) : State := (0,θ,-(1/((n:ℝ)+2)))
    have hγ : Tendsto γ atTop (𝓝 (contact θ)) := by
      have hh : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [neg_zero] using tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds hh.neg)
    apply enters_membership_gives_frontier_of_tendsto_low hDis hIn hLow
      ⟨0,hSub hC⟩ hγ
    intro n
    have hpos : 0<1/((n:ℝ)+2) := by positivity
    have hmem : γ n∈physicalWindow (-2) 2 := by
      have h : 1/((n:ℝ)+2)≤1/2 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      exact ⟨by linarith,by linarith⟩
    exact quotient_critical_below_axis_enters_low hL hr M hd hκ hAxis hInner (γ n) hmem rfl
      (neg_neg_of_pos hpos)

#print axioms movingCritical_zero_preimage
#print axioms critical_moving_quotient_contact_and_frontier

end
end BasinCrisis
