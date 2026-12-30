import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherRecurrence

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

private theorem firstHigherAnchor_continuousOn (b α : ℝ) (hb : 24 ≤ b)
    {M : ℕ} (hM : 0 < M) {U : Set ℝ} (hU : IsOpen U)
    (hwin : U⊆initialTwistWindow)
    (hret : ∀ τ∈U, initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    ContinuousOn (firstHigherAnchor b α (scaleAnisotropy b (by linarith)) M i) U := by
  intro τ hτ
  obtain ⟨_,hD,_⟩ := firstHigherEndpoint_velocity_close b α τ hb hM hU hτ hwin hret i false
  exact ((AddCircle.continuous_mk' 1).continuousAt.comp hD.continuousAt).continuousWithinAt

private theorem isClosed_circleDist_sublevel {K : Set ℝ} (hK : IsClosed K)
    {f g : ℝ→UnitAddCircle} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (R : ℝ) : IsClosed (K ∩ {t | dist (f t) (g t)≤R}) := by
  have hsub : ContinuousOn (fun t => dist (f t) (g t)) K := by
    intro t ht
    exact Filter.Tendsto.dist (f := f) (g := g) (hf t ht) (hg t ht)
  exact hsub.preimage_isClosed_of_isClosed hK isClosed_Iic

set_option maxHeartbeats 450000 in
/-- Finite exclusion at the first higher region. On any closed subinterval
of a surviving twist domain, if the same-component Diophantine bound and
the stated volume budget hold, a positive-measure open set of twists has
all the required separations for this finite next return horizon. -/
theorem firstHigherTwist_positive_measure_no_short_returns_on_interval
    (b α σ ε l r : ℝ) (hb : 24 ≤ b) (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {U : Set ℝ} (hU : IsOpen U) (hK : Icc l r⊆U)
    (hwin : U⊆initialTwistWindow)
    (hret : ∀ τ∈U, initialNoShortReturn b τ (α:UnitAddCircle) M)
    (hω : (α:UnitAddCircle)∈BaseDiophantine.good σ)
    (hgap : ε+firstHigherWidth b M ≤ σ/(N:ℝ)^2)
    (hbudget : 256*(N:ℝ)*(ε+2*firstHigherWidth b M)/initialVelocityMargin < r-l) :
    ∃ V : Set ℝ, IsOpen V ∧ 0<volume V ∧ V⊆Ioo l r ∧
      ∀ τ∈V, ∀ n : ℕ, 0 < n → n≤N →
        let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
          ε < dist y (x+(n:ℤ) • (α:UnitAddCircle)) := by
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let K := Icc l r
  let R := ε+2*firstHigherWidth b M
  let Index := Fin N × InitialArcLabel × InitialArcLabel
  let cut (k : Index) : Set ℝ :=
    if k.2.1=k.2.2 then ∅ else
      firstHigherAnchorExclusion b α a M K (((k.1.1:ℤ)+1) • (α:UnitAddCircle)) R k.2.1 k.2.2
  let Bad := ⋃ k, cut k
  have hclosed : IsClosed Bad := by
    apply isClosed_iUnion_of_finite
    intro k
    unfold cut
    split
    · exact isClosed_empty
    · let v := (((k.1.1:ℤ)+1) • (α:UnitAddCircle))
      have hC (i : InitialArcLabel) : ContinuousOn (firstHigherAnchor b α a M i) K :=
        (firstHigherAnchor_continuousOn b α hb hM hU hwin hret i).mono hK
      have hg : ContinuousOn (fun τ => firstHigherAnchor b α a M k.2.1 τ+v) K :=
        (hC k.2.1).add continuousOn_const
      exact isClosed_circleDist_sublevel isClosed_Icc (hC k.2.2) hg R
  have hbad : volume Bad ≤ ENNReal.ofReal (256*(N:ℝ)*R/initialVelocityMargin) := by
    let z := ENNReal.ofReal (16*R/initialVelocityMargin)
    have hcut (k : Index) : volume (cut k)≤z := by
      unfold cut
      split
      · simp
      · exact firstHigherAnchorExclusion_volume_le b α hb hErr hM hU hK (convex_Icc l r)
          hwin hret _ R (by assumption)
    calc
      _ ≤ ∑ k : Index, volume (cut k) := measure_iUnion_fintype_le volume _
      _ ≤ ∑ _ : Index, z := Finset.sum_le_sum (fun k _ => hcut k)
      _ = _ := by
        have hn : Fintype.card Index = N*16 := by
          simp [Index,InitialArcLabel,Fintype.card_prod,Fintype.card_bool]
        rw [Finset.sum_const,Finset.card_univ,hn,nsmul_eq_mul]
        have hc : ((N*16:ℕ):ℝ≥0∞) = ENNReal.ofReal ((N:ℝ)*16) := by
          simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ENNReal.ofReal_natCast (N*16)).symm
        rw [hc]
        unfold z
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  let V := Ioo l r \ Bad
  have hv : 0<volume V := by
    have hη := initialVelocityMargin_pos
    have hR : 0≤R := by unfold R firstHigherWidth; positivity
    have hlen : 0 < r-l :=
      (show 0≤256*(N:ℝ)*R/initialVelocityMargin by positivity).trans_lt hbudget
    have hlt := hbad.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hlen).mpr hbudget)
    by_contra! hne
    have hz : volume V=0 := bot_unique hne
    have hs := measure_diff_add_inter (μ := volume) (Ioo l r) hclosed.measurableSet
    change volume V+volume (Ioo l r ∩ Bad)=volume (Ioo l r) at hs
    rw [hz,zero_add,Real.volume_Ioo] at hs
    exact hlt.not_ge (hs ▸ measure_mono inter_subset_right)
  refine ⟨V,isOpen_Ioo.sdiff hclosed,hv,fun _ hτ => hτ.1,?_⟩
  intro τ hτ n hn hnN p x hx y hy
  have htU := hK (Ioo_subset_Icc_self hτ.1)
  have ht := hwin htU
  have hx' := firstHigherCritical_subset_initial b p M hx
  have hy' := firstHigherCritical_subset_initial b p M hy
  change x∈firstCritical b τ at hx'
  change y∈firstCritical b τ at hy'
  rw [firstCritical_four_arcs b τ hb ht] at hx' hy'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy'
  by_cases hij : i=j
  · subst j
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    have hcmp : (n:ℝ)^2≤(N:ℝ)^2 := by gcongr
    have hg : ε+firstHigherWidth b M ≤ σ/((n:ℤ):ℝ)^2 := by
      simpa only [Int.cast_natCast] using
        hgap.trans (div_le_div_of_nonneg_left hσ.le (sq_pos_of_pos hpos) hcmp)
    exact firstHigherCritical_no_same_return hb ht hM (hret τ htU) hω
      (by exact_mod_cast hn.ne') hg i ⟨hx,hi⟩ ⟨hy,hj⟩
  · by_contra! hclose
    let k : Fin N := ⟨n-1,by omega⟩
    have hk : ((k.1:ℤ)+1)=(n:ℤ) := by dsimp [k]; omega
    apply hτ.2
    refine mem_iUnion.mpr ⟨(k,i,j),?_⟩
    unfold cut
    rw [if_neg hij,hk]
    exact firstHigher_cross_return_mem_exclusion b α τ hb ht hM (hret τ htU)
      (Ioo_subset_Icc_self hτ.1) _ i j ⟨hx,hi⟩ ⟨hy,hj⟩ hclose

#print axioms firstHigherTwist_positive_measure_no_short_returns_on_interval

end
end AutonomousStrange.BaseProjective
