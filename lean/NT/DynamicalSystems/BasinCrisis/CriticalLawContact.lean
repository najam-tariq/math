import NT.DynamicalSystems.BasinCrisis.CriticalMovingContact
import NT.DynamicalSystems.BasinCrisis.PhysicalContactLimit
import NT.DynamicalSystems.BasinCrisis.PhysicalSupportFoldApproach

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

/-- A compact invariant support in the upper moving band which
reaches the center sheet contains the critical rotating circle.
Minimize height on the support's center slice: both the outer
margin and the local quadratic fold lower any positive minimum. -/
theorem critical_contact_subset_of_compact_support
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {α : ℝ} (hα : Irrational α) (hRot : ∀ θ : ℝ, L (0,θ,0)=(0,θ+α,0))
    {r d κ : ℝ} (M : PostcriticalOuterMargins L r d)
    (hd : 0<d) (hκ : 0<κ)
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    (hInner : ∀ θ z, z∈Icc lowTop 2 → |z|≤r → (L (0,θ,z)).2.2≤z-κ*z^2)
    {l : ℝ→ℝ} (hl : Periodic l 1)
    {S : Set State} (hS : IsCompact S) (hBand : S⊆movingUpperBand l)
    (hInv : MapsTo (quotientPhysicalLift L) S S) (hMeet : ∃ p∈S, p.1=0) :
    range contact⊆S := by
  let K := S∩{p : State | p.1=0}
  have hK : IsCompact K := hS.inter_right (isClosed_eq continuous_fst continuous_const)
  have hNe : K.Nonempty := hMeet
  obtain ⟨p,hp,hMin⟩ := hK.exists_isMinOn hNe (continuous_snd.snd.continuousOn)
  rcases p with ⟨x,θ,z⟩
  have hx : x=0 := hp.2
  subst x
  have hz : z∈Icc 0 highTop := by
    have hb := hBand hp.1
    change movingBarrierShiftQuotient l (0,θ,z)∈upperBand at hb
    rw [movingBarrierShift_axis hl] at hb
    exact hb
  obtain ⟨t,_,ht⟩ := AddCircle.eq_coe_Ico θ
  have hpLift : liftProjection (0,t,z)=(0,θ,z) := by
    change (((0:ℝ):Circle),(t:Circle),z)=(0,θ,z)
    rw [AddCircle.coe_zero,ht]
  have hz' : z∈Icc lowTop 2 :=
    ⟨(by norm_num : lowTop ≤ 0).trans hz.1,hz.2.trans (by norm_num)⟩
  have hz'' : z∈Icc (-2:ℝ) 2 := ⟨(by norm_num : (-2:ℝ)≤0).trans hz.1,hz'.2⟩
  have hQ : quotientPhysicalLift L (0,θ,z)=liftProjection (L (0,t,z)) := by
    rw [←hpLift,quotientPhysicalLift_semiconj hL]
  have h0 : z=0 := by
    by_contra hn
    have hz₀ : 0<z := lt_of_le_of_ne hz.1 (Ne.symm hn)
    have hDown : (L (0,t,z)).2.2<z := by
      by_cases hr : |z|≤r
      · exact (hInner t z hz' hr).trans_lt (sub_lt_self _ (mul_pos hκ (sq_pos_of_pos hz₀)))
      · exact (M.centre_down t z hz' (le_of_lt (lt_of_not_ge hr))).trans_lt (sub_lt_self _ hd)
    have hmem : quotientPhysicalLift L (0,θ,z)∈K := by
      refine ⟨hInv hp.1,?_⟩
      change (quotientPhysicalLift L (0,θ,z)).1=0
      rw [hQ]
      change (((L (0,t,z)).1:ℝ):Circle)=0
      rw [hAxis t z hz'',AddCircle.coe_zero]
    have hle : z≤(L (0,t,z)).2.2 := by
      have hb := hMin hmem
      rw [hQ] at hb
      exact hb
    exact (not_le_of_gt hDown) hle
  have hContact : contact θ∈S := by
    change ((0,θ,0):State)∈S
    rw [←h0]
    exact hp.1
  let C := contact ⁻¹' S
  have hC : IsClosed C := hS.isClosed.preimage
    (show Continuous contact from continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hMap : MapsTo (fun θ : Circle => θ+(α:Circle)) C C := by
    intro q hq
    change contact (q+(α:Circle))∈S
    rw [←quotient_axis_rotation hL α hRot]
    exact hInv hq
  have hAll := irrational_rotation_closed_trap_eq_univ hα hC ⟨θ,hContact⟩ hMap
  rintro _ ⟨q,rfl⟩
  change q∈C
  rw [hAll]
  exact mem_univ _

/-- The support of an invariant probability is forward invariant
under a continuous map. -/
theorem invariant_probability_support_forward {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {F : X→X} (hF : Continuous F) (m : ProbabilityMeasure X)
    (hInv : MeasurePreserving F (m : Measure X) (m : Measure X)) :
    MapsTo F (m : Measure X).support (m : Measure X).support := by
  have hh := support_mapsTo_map hF (m : Measure X)
  rwa [hInv.map_eq] at hh

#print axioms critical_contact_subset_of_compact_support
#print axioms invariant_probability_support_forward

end
end BasinCrisis
