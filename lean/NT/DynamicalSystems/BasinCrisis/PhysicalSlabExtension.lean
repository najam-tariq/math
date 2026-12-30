import NT.DynamicalSystems.BasinCrisis.PhysicalSlabCutoff
import NT.DynamicalSystems.BasinCrisis.PhysicalSheetCriticalCircle

namespace BasinCrisis

open Set Metric Function
open scoped BoundedContinuousFunction Topology
noncomputable section

/-- The literal physical reference with the two parameters in the
input, rather than fixed outside the map. -/
def physicalReferenceFamily (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput) : LiftState :=
  ((4*(k:ℝ)+1)*p.2,(physicalReferenceCenter δ ε η p).1)

theorem physicalReferenceFamily_contDiff (k : ℕ) (δ ε η : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (physicalReferenceFamily k δ ε η) := by
  unfold physicalReferenceFamily
  have h := physicalReferenceCenter_contDiff δ ε η m
  exact (show ContDiff ℝ m (fun p : PhysicalSheetInput => (4*(k:ℝ)+1)*p.2) by fun_prop).prodMk h.fst

def physicalLocalCylinder (c : PhysicalSheetSlabCoordinates) (R : ℝ) : Set PhysicalSheetInput :=
  physicalSheetSlabProjection ⁻¹' ball c R

/-- Extend only the perturbation of the physical reference. Outside
the support cylinder the exact reference map is retained. -/
def physicalSlabLocalLift (k : ℕ) (δ ε η : ℝ) {c : PhysicalSheetSlabCoordinates}
    (b : ContDiffBump c) (L : PhysicalSheetInput→LiftState) (p : PhysicalSheetInput) : LiftState :=
  physicalReferenceFamily k δ ε η p+
    physicalSheetSlabCutoff b p • (L p-physicalReferenceFamily k δ ε η p)

theorem physicalSlabLocalLift_eq_of_inner (k : ℕ) (δ ε η : ℝ)
    {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) (L : PhysicalSheetInput→LiftState)
    {p : PhysicalSheetInput} (hp : physicalSheetSlabProjection p ∈ closedBall c b.rIn) :
    physicalSlabLocalLift k δ ε η b L p = L p := by
  have hb : physicalSheetSlabCutoff b p = 1 := b.one_of_mem_closedBall hp
  rw [physicalSlabLocalLift,hb,one_smul,add_sub_cancel]

theorem physicalSlabLocalLift_eventuallyEq_of_inner (k : ℕ) (δ ε η : ℝ)
    {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) (L : PhysicalSheetInput→LiftState)
    {p : PhysicalSheetInput} (hp : p ∈ physicalLocalCylinder c b.rIn) :
    physicalSlabLocalLift k δ ε η b L =ᶠ[𝓝 p] L := by
  have hU : IsOpen (physicalLocalCylinder c b.rIn) :=
    isOpen_ball.preimage physicalSheetSlabProjection.continuous
  filter_upwards [hU.mem_nhds hp] with q hq
  exact physicalSlabLocalLift_eq_of_inner k δ ε η b L (ball_subset_closedBall hq)

private def physicalCenterInclusion : (ℝ×ℝ) →L[ℝ] PhysicalSheetCenter :=
  ContinuousLinearMap.inl ℝ (ℝ×ℝ) (ℝ×ℝ)

private def physicalLiftCenterProjection : LiftState →L[ℝ] PhysicalSheetCenter :=
  physicalCenterInclusion.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))

private theorem physicalLiftCenterProjection_norm : ‖physicalLiftCenterProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change max ‖p.2‖ ‖(0:ℝ×ℝ)‖ ≤ 1*max ‖p.1‖ ‖p.2‖
  rw [norm_zero,max_eq_left (norm_nonneg _),one_mul]
  exact le_max_right _ _

private theorem physicalLiftFirst_norm : ‖ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖p.1‖ ≤ 1*max ‖p.1‖ ‖p.2‖
  rw [one_mul]
  exact le_max_left _ _

set_option maxHeartbeats 1000000 in
/-- A single local four-jet bound on the literal physical error
suffices for all the two kinds of global bound used by the sheet. -/
theorem physicalSlabLocalLift_jet_bounds_of_cutoff_bound
    {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c) {A : ℝ} (hA : 1 ≤ A)
    (hBound : ∀ p (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (physicalSheetSlabCutoff b) p‖ ≤ A)
    (k : ℕ) (δ ε η R σ : ℝ) (L : PhysicalSheetInput→LiftState) (hR : b.rOut < R) (hσ : 0 ≤ σ)
    (hL : ContDiffOn ℝ 4 L (physicalLocalCylinder c R))
    (hLocal : ∀ p ∈ physicalLocalCylinder c R, ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) :
      let F := physicalSlabLocalLift k δ ε η b L
      ContDiff ℝ 4 F ∧
        (∀ p (j : ℕ), j ≤ 4 →
          ‖iteratedFDeriv ℝ j (physicalSheetHorizontalResidual k F) p‖ ≤ 16*A*σ) ∧
        (∀ p (j : ℕ), j ≤ 4 →
          ‖iteratedFDeriv ℝ j (physicalSheetForwardCenter F-physicalReferenceCenter δ ε η) p‖ ≤
            16*A*σ) := by
  let U := physicalLocalCylinder c R
  let ref := physicalReferenceFamily k δ ε η
  let E := fun p => physicalSheetSlabCutoff b p • (L-ref) p
  let F := physicalSlabLocalLift k δ ε η b L
  have hU : IsOpen U := isOpen_ball.preimage physicalSheetSlabProjection.continuous
  have htU : tsupport (physicalSheetSlabCutoff b) ⊆ U := by
    intro p hp
    have hh := physicalSheetSlabCutoff_tsupport b hp
    change dist (physicalSheetSlabProjection p) c ≤ b.rOut at hh
    exact hh.trans_lt hR
  have hRef := physicalReferenceFamily_contDiff k δ ε η 4
  have hUdiff : ContDiffOn ℝ 4 (L-ref) U := hL.sub hRef.contDiffOn
  obtain ⟨hE,hErr⟩ := cutoff_smul_iteratedFDeriv_bound hU (physicalSheetSlabCutoff_contDiff b 4)
    htU hUdiff (show 0 ≤ A by linarith) hσ hBound hLocal
  have hE' : ContDiff ℝ 4 E := hE
  have hf : ContDiff ℝ 4 F := hRef.add hE
  have hP : physicalSheetHorizontalResidual k F =
      (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)) ∘ E := by
    funext p
    change (4*(k:ℝ)+1)*p.2 + (E p).1 - (4*(k:ℝ)+1)*p.2 = (E p).1
    abel
  have hY : physicalSheetForwardCenter F-physicalReferenceCenter δ ε η =
      physicalLiftCenterProjection ∘ E := by
    funext p
    change (((ref p).2+(E p).2)-(ref p).2,p.1.2-p.1.2) = ((E p).2,0)
    rw [add_sub_cancel_left,sub_self]
  have hproj {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (M : LiftState →L[ℝ] G) (hM : ‖M‖ ≤ 1) (p : PhysicalSheetInput) (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedFDeriv ℝ j (M ∘ E) p‖ ≤ 16*A*σ := by
    have hc := M.norm_iteratedFDeriv_comp_left (hE'.contDiffAt (x:=p))
      (show (j:WithTop ℕ∞) ≤ (4:WithTop ℕ∞) by exact_mod_cast hj)
    have hN : ‖iteratedFDeriv ℝ j E p‖ ≤ A*σ*2^j := hErr p j hj
    have h2 : (2:ℝ)^j ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj).trans_eq (by norm_num)
    have hprod : 0 ≤ A*σ := mul_nonneg (by linarith) hσ
    calc
      _ ≤ ‖M‖ * ‖iteratedFDeriv ℝ j E p‖ := hc
      _ ≤ ‖iteratedFDeriv ℝ j E p‖ := mul_le_of_le_one_left (norm_nonneg _) hM
      _ ≤ A*σ*2^j := hN
      _ ≤ A*σ*16 := mul_le_mul_of_nonneg_left h2 hprod
      _ = 16*A*σ := by ring
  exact ⟨hf, by rw [hP]; exact hproj _ physicalLiftFirst_norm,
    by rw [hY]; exact hproj _ physicalLiftCenterProjection_norm⟩

/-- Choose the cutoff budget once for all centers with the same
radii. No extra closeness assumption is paid for changing the
angular seed. -/
theorem physicalSlabLocalLift_jet_bounds_uniform
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (c : PhysicalSheetSlabCoordinates) (b : ContDiffBump c),
      b.rIn=b0.rIn → b.rOut=b0.rOut →
      ∀ (k : ℕ) (δ ε η R σ : ℝ) (L : PhysicalSheetInput→LiftState), b.rOut < R → 0 ≤ σ →
      ContDiffOn ℝ 4 L (physicalLocalCylinder c R) →
      (∀ p ∈ physicalLocalCylinder c R, ∀ j : ℕ, j ≤ 4 →
        ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) →
      let F := physicalSlabLocalLift k δ ε η b L
      ContDiff ℝ 4 F ∧
        (∀ p (j : ℕ), j ≤ 4 →
          ‖iteratedFDeriv ℝ j (physicalSheetHorizontalResidual k F) p‖ ≤ 16*A*σ) ∧
        (∀ p (j : ℕ), j ≤ 4 →
          ‖iteratedFDeriv ℝ j (physicalSheetForwardCenter F-physicalReferenceCenter δ ε η) p‖ ≤
            16*A*σ) := by
  obtain ⟨A,hA,hAll⟩ := physicalSheetSlabCutoff_bounds_uniform b0 4
  exact ⟨A,hA,fun c b hi ho => physicalSlabLocalLift_jet_bounds_of_cutoff_bound b hA (hAll c b hi ho)⟩

private theorem physicalReferenceFamily_phase_shift (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput) :
    physicalReferenceFamily k δ ε η (p+(physicalSheetPhaseDeck,0)) =
      physicalReferenceFamily k δ ε η p+(0,1,0) := by
  have h := physicalReferenceCenter_shift δ ε η 0 1 0 0 0 p
  simp only [Int.cast_zero,Int.cast_one,zero_mul,zero_sub,mul_zero,neg_zero,add_zero] at h
  change ((4*(k:ℝ)+1)*(p.2+0),
    (physicalReferenceCenter δ ε η (p+(physicalSheetPhaseDeck,0))).1) =
    ((4*(k:ℝ)+1)*p.2+0,(physicalReferenceCenter δ ε η p).1+(1,0))
  rw [show physicalReferenceCenter δ ε η (p+(physicalSheetPhaseDeck,0)) = _ from h]
  simp only [add_zero,Prod.fst_add]

theorem physicalSlabLocalLift_phase_deck (k : ℕ) (δ ε η : ℝ) {c : PhysicalSheetSlabCoordinates}
    (b : ContDiffBump c) {R : ℝ} (hR : b.rOut < R) (L : PhysicalSheetInput→LiftState)
    (hDeck : ∀ p ∈ physicalLocalCylinder c R,
      L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) (p : PhysicalSheetInput) :
    physicalSheetMap (physicalSlabLocalLift k δ ε η b L) (p+(physicalSheetPhaseDeck,0)) =
      physicalSheetMap (physicalSlabLocalLift k δ ε η b L) p+(physicalSheetPhaseDeck,0) := by
  let d : PhysicalSheetInput := (physicalSheetPhaseDeck,0)
  let e : LiftState := (0,1,0)
  let F := physicalSlabLocalLift k δ ε η b L
  have hproj : physicalSheetSlabProjection (p+d)=physicalSheetSlabProjection p := by
    rw [map_add,show physicalSheetSlabProjection d=0 by rfl,add_zero]
  have hχ : physicalSheetSlabCutoff b (p+d)=physicalSheetSlabCutoff b p := congrArg b hproj
  have href : physicalReferenceFamily k δ ε η (p+d)=physicalReferenceFamily k δ ε η p+e :=
    physicalReferenceFamily_phase_shift k δ ε η p
  have hF : F (p+d)=F p+e := by
    change physicalReferenceFamily k δ ε η (p+d) +
      physicalSheetSlabCutoff b (p+d) • (L (p+d)-physicalReferenceFamily k δ ε η (p+d)) =
      (physicalReferenceFamily k δ ε η p+
        physicalSheetSlabCutoff b p • (L p-physicalReferenceFamily k δ ε η p))+e
    rw [hχ,href]
    by_cases hp : p ∈ physicalLocalCylinder c R
    · rw [show L (p+d)=L p+e from hDeck p hp,add_sub_add_right_eq_sub]
      abel
    · have hc : physicalSheetSlabCutoff b p=0 := by
        apply b.zero_of_le_dist
        exact hR.le.trans (le_of_not_gt hp)
      simp only [hc,zero_smul,add_zero]
  change (((F (p+d)).2,_),(F (p+d)).1) = _
  rw [hF]
  rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
  simp [physicalSheetMap,physicalSheetForwardCenter,physicalSheetPhaseDeck,F,e,Prod.mk_add_mk]

#print axioms physicalSlabLocalLift_eventuallyEq_of_inner
#print axioms physicalSlabLocalLift_jet_bounds_of_cutoff_bound
#print axioms physicalSlabLocalLift_jet_bounds_uniform
#print axioms physicalSlabLocalLift_phase_deck

end
end BasinCrisis
