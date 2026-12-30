import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveRecurrenceStrips
import NT.DynamicalSystems.AutonomousAttractor.BaseDiophantine

namespace AutonomousStrange.BaseProjective

open Set Function MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

theorem circle_dist_le_lift_dist (x y : ℝ) :
    dist (x:UnitAddCircle) (y:UnitAddCircle) ≤ |x-y| := by
  rw [dist_eq_norm,← AddCircle.coe_sub,← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem initialArc_dist_anchor_le (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (i : InitialArcLabel) {x : UnitAddCircle} (hx : x∈initialArc (initialBandRadius b) τ i) :
    dist x (initialAnchor b τ i) ≤ 3/b := by
  obtain ⟨u,hu,rfl⟩ := hx
  let l := initialEndpoint (initialBandRadius b) τ i false
  let r := initialEndpoint (initialBandRadius b) τ i true
  have hw := initialArc_width_le b τ hb hτ i
  change u∈Ioo l r at hu
  change dist (u:UnitAddCircle) (l:UnitAddCircle) ≤ _
  refine (circle_dist_le_lift_dist _ _).trans ?_
  rw [abs_of_pos (sub_pos.mpr hu.1)]
  exact (sub_le_sub_right hu.2.le _).trans hw

theorem initialArc_dist_le (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (i : InitialArcLabel) {x y : UnitAddCircle}
    (hx : x∈initialArc (initialBandRadius b) τ i) (hy : y∈initialArc (initialBandRadius b) τ i) :
    dist x y ≤ 3/b := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have hw := initialArc_width_le b τ hb hτ i
  refine (circle_dist_le_lift_dist _ _).trans (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [hu.1,hv.2,hw]
  · linarith only [hu.2,hv.1,hw]

/-- A Diophantine lower bound that exceeds the arc width plus the
requested margin excludes the whole same-component return. -/
theorem initialArc_no_same_return {b τ σ ε : ℝ} (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {ω : UnitAddCircle} (hω : ω∈BaseDiophantine.good σ) {n : ℤ} (hn : n≠0)
    (hgap : ε+3/b ≤ σ/(n:ℝ)^2) (i : InitialArcLabel)
    {x y : UnitAddCircle} (hx : x∈initialArc (initialBandRadius b) τ i)
    (hy : y∈initialArc (initialBandRadius b) τ i) :
    ε < dist y (x+n • ω) := by
  have hω' := hω n hn
  have hd := initialArc_dist_le b τ hb hτ i hy hx
  by_contra! hclose
  have hin : ‖n • ω‖ ≤ ε+3/b := calc
    _ = dist (x+n • ω) x := by rw [dist_eq_norm,add_sub_cancel_left]
    _ ≤ dist (x+n • ω) y+dist y x := dist_triangle _ _ _
    _ ≤ _ := add_le_add (by rwa [dist_comm]) hd
  exact hω'.not_ge (hin.trans hgap)

def anchorExclusion (b : ℝ) (v : UnitAddCircle) (R : ℝ) (i j : InitialArcLabel) : Set ℝ :=
  initialTwistWindow ∩ {τ | dist (initialAnchor b τ j) (initialAnchor b τ i+v) ≤ R}

theorem anchorExclusion_closed (b : ℝ) (v : UnitAddCircle) (R : ℝ) (i j : InitialArcLabel) :
    IsClosed (anchorExclusion b v R i j) := by
  have hc (k : InitialArcLabel) : Continuous (fun τ => initialAnchor b τ k) :=
    (AddCircle.continuous_mk' (1:ℝ)).comp (initialRealAnchor_continuous b k)
  exact isClosed_Icc.inter (isClosed_le ((hc j).dist ((hc i).add continuous_const)) continuous_const)

theorem anchorExclusion_measurable (b : ℝ) (v : UnitAddCircle) (R : ℝ) (i j : InitialArcLabel) :
    MeasurableSet (anchorExclusion b v R i j) :=
  (anchorExclusion_closed b v R i j).measurableSet

theorem rounded_bounded_lift {z : ℝ} (h₀ : -2 ≤ z) (h₁ : z ≤ 1) :
    ∃ k : Fin 4, (round z:ℝ)=(k:ℝ)-2 := by
  let m := round z
  have hround : -(1/2:ℝ) ≤ z-(m:ℝ) ∧ z-(m:ℝ) ≤ 1/2 := abs_le.mp (abs_sub_round z)
  have hm₀ : -2 ≤ m := by
    by_contra! h
    have hm : m ≤ -3 := by omega
    have hreal : (m:ℝ) ≤ -3 := by exact_mod_cast hm
    linarith [hround.2]
  have hm₁ : m ≤ 1 := by
    by_contra! h
    have hm : 2 ≤ m := by omega
    have hreal : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith [hround.1]
  let k : Fin 4 := ⟨(m+2).toNat,by omega⟩
  have hk : ((k:ℕ):ℤ)=m+2 := Int.toNat_of_nonneg (by omega)
  have hreal : (k:ℝ)=(m:ℝ)+2 := by exact_mod_cast hk
  change ∃ k : Fin 4, (m:ℝ)=(k:ℝ)-2
  exact ⟨k,by linarith⟩

private theorem anchorExclusion_ordered_bound {b R : ℝ} (hb : 24 ≤ b) (_hR : 0 ≤ R)
    (v : UnitAddCircle) {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j) :
    volume (anchorExclusion b v R i j) ≤ ENNReal.ofReal (8*R/initialVelocityMargin) := by
  have hv' : v∈((↑) : ℝ → UnitAddCircle) '' Icc 0 ((0:ℝ)+1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨t,ht,hv⟩ := hv'
  let f := anchorDifference b i j
  let s (k : Fin 4) := realRecurrenceStrip initialTwistWindow f (t+((k:ℝ)-2)) R
  have hcover : anchorExclusion b v R i j ⊆ ⋃ k, s k := by
    intro τ hτ
    have hτ' := hτ.1
    have hd := hτ.2
    let z := f τ-t
    have hδ := initialBandRadius_pos_le hb
    have hi := initialEndpoint_fundamental hδ.1.le hδ.2 hτ' i false
    have hj := initialEndpoint_fundamental hδ.1.le hδ.2 hτ' j false
    have hz₀ : -2 ≤ z := by
      change -2 ≤ (initialEndpoint _ _ j false-initialEndpoint _ _ i false)-t
      linarith [hj.1,hi.2,ht.2]
    have hz₁ : z ≤ 1 := by
      change (initialEndpoint _ _ j false-initialEndpoint _ _ i false)-t ≤ 1
      linarith [hj.2,hi.1,ht.1]
    have he : dist (initialAnchor b τ j) (initialAnchor b τ i+v) =
        |z-(round z:ℝ)| := by
      have hq : initialAnchor b τ j-(initialAnchor b τ i+v)=(z:UnitAddCircle) := by
        change (initialRealAnchor b τ j:UnitAddCircle)-((initialRealAnchor b τ i:UnitAddCircle)+v) =
          (((initialRealAnchor b τ j-initialRealAnchor b τ i)-t:ℝ):UnitAddCircle)
        rw [← hv,AddCircle.coe_sub,AddCircle.coe_sub]
        abel
      rw [dist_eq_norm,hq,AddCircle.norm_eq]
      simp
    obtain ⟨k,hk⟩ := rounded_bounded_lift hz₀ hz₁
    have he' : |f τ-(t+((k:ℝ)-2))| ≤ R := by
      change dist (initialAnchor b τ j) (initialAnchor b τ i+v) ≤ R at hd
      rw [he,hk] at hd
      simpa only [z,sub_sub] using hd
    exact mem_iUnion.mpr ⟨k,hτ',he'⟩
  have hsum : (∑ k : Fin 4, ENNReal.ofReal (2*R/initialVelocityMargin)) =
      ENNReal.ofReal (8*R/initialVelocityMargin) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (4:ℝ≥0∞)*ENNReal.ofReal (2*R/initialVelocityMargin)=_
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    congr 1
    ring
  refine (measure_mono hcover).trans ((measure_iUnion_fintype_le volume s).trans ?_)
  rw [← hsum]
  apply Finset.sum_le_sum
  intro k _
  exact realRecurrenceStrip_volume_le initialVelocityMargin_pos _
    (fun _ hx _ hy hxy => anchorDifference_expands b hb hij hx hy hxy)

theorem anchorExclusion_volume_le {b R : ℝ} (hb : 24 ≤ b) (hR : 0 ≤ R)
    (v : UnitAddCircle) {i j : InitialArcLabel} (hij : i≠j) :
    volume (anchorExclusion b v R i j) ≤ ENNReal.ofReal (8*R/initialVelocityMargin) := by
  have hinj : ∀ i j : InitialArcLabel, initialVelocityRank i = initialVelocityRank j → i=j := by
    decide +kernel
  rcases lt_or_gt_of_ne (fun h => hij (hinj i j h)) with h | h
  · exact anchorExclusion_ordered_bound hb hR v h
  · have he : anchorExclusion b v R i j = anchorExclusion b (-v) R j i := by
      ext τ
      change (_ ∧ dist (initialAnchor b τ j) (initialAnchor b τ i+v) ≤ R) ↔
        (_ ∧ dist (initialAnchor b τ i) (initialAnchor b τ j+ -v) ≤ R)
      have hd : dist (initialAnchor b τ j) (initialAnchor b τ i+v) =
          dist (initialAnchor b τ i) (initialAnchor b τ j+ -v) := by
        rw [← dist_add_right (initialAnchor b τ j) (initialAnchor b τ i+v) (-v)]
        simp only [add_neg_cancel_right]
        rw [dist_comm]
      rw [hd]
    rw [he]
    exact anchorExclusion_ordered_bound hb hR (-v) h

#print axioms initialArc_no_same_return
#print axioms anchorExclusion_volume_le

end
end AutonomousStrange.BaseProjective
