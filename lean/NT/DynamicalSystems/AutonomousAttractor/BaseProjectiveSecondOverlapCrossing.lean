import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripFactorization

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

theorem firstStrip_difference_between_extremes (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M)
    {u : ℝ} (hu : (u:UnitAddCircle)∈firstCritical b τ)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let g := firstStripGraphDifference α a id (fun _ => τ) x y M u
    firstStripLowerDiff b α a id (fun _ => τ) M u ≤ g ∧
      g ≤ firstStripUpperDiff b α a id (fun _ => τ) M u := by
  have hb₀ : 0 < b := by linarith
  have harr := firstScale_arc_realization b (by linarith)
  rw [harr.2] at hx
  rw [harr.1] at hy
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  obtain ⟨hF,hB⟩ := firstStrip_realLifts_strictMonoOn_seeds b α τ hb hτ hM hNR hu
  have hc : halfAngleCut b⁻¹ ≤ 1-halfAngleCut b⁻¹ := hs.1.trans hs.2
  have he : -halfAngleCut ((b⁻¹)^3) ≤ halfAngleCut ((b⁻¹)^3) := ht.1.trans ht.2
  exact ⟨sub_le_sub (hF.monotoneOn (left_mem_Icc.mpr hc) hs hs.1)
      (hB.monotoneOn ht (right_mem_Icc.mpr he) ht.2),
    sub_le_sub (hF.monotoneOn hs (right_mem_Icc.mpr hc) hs.2)
      (hB.monotoneOn (left_mem_Icc.mpr he) ht ht.1)⟩

theorem firstStripGraphDifference_continuous_at_fixed_twist (α τ : ℝ) (a : Pos)
    (x y : UnitAddCircle) (m : ℕ) :
    Continuous (firstStripGraphDifference α a id (fun _ => τ) x y m) := by
  let p : Parameter := (α,a,τ)
  have hq := AddCircle.continuous_mk' (1:ℝ)
  have hF : Continuous (firstForwardStripCurve α a id (fun _ => τ) x m) :=
    continuous_snd.comp (((baseReturn p).continuous.iterate m).comp
      ((hq.comp (continuous_id.sub continuous_const)).prodMk continuous_const))
  have hB : Continuous (firstBackwardStripCurve α a id (fun _ => τ) y m) :=
    continuous_snd.comp (((baseReturn p).symm.continuous.iterate m).comp
      ((hq.comp (continuous_id.add continuous_const)).prodMk continuous_const))
  exact (smallAngleLift_continuous.comp hF).sub (smallAngleLift_continuous.comp hB)

private theorem iterate_open (F : Torus ≃ₜ Torus) :
    ∀ n : ℕ, IsOpenMap (F^[n]) := by
  intro n
  induction n with
  | zero =>
    change IsOpenMap (id : Torus→Torus)
    intro s hs
    simpa only [image_id] using hs
  | succ n ih =>
    rw [show F^[n+1]=(F : Torus→Torus) ∘ (F^[n]) from
      funext (iterate_succ_apply' F n)]
    exact F.isOpenMap.comp ih

private theorem interior_center_match_mem_overlap (b α τ : ℝ) (a : Pos)
    (hb : 1 < b) (J : Set UnitAddCircle) (hoJ : IsOpen J) {m : ℕ} (hm : 0 < m) {u : ℝ}
    (hu : (u:UnitAddCircle)∈J)
    (he : firstForwardStripCurve α a id (fun _ => τ) ((1/2:ℝ):UnitAddCircle) m u =
      firstBackwardStripCurve α a id (fun _ => τ) 0 m u) :
    (u:UnitAddCircle)∈interior (Prod.fst '' criticalOverlap b (α,a,τ) J m) := by
  let p : Parameter := (α,a,τ)
  let F := baseReturn p
  let θ := (u:UnitAddCircle)
  let z := firstForwardCenter p m θ
  let w := firstBackwardCenter p m θ
  let A : Set Torus := {z | phaseOrbit p z.1 (m-1)∈J ∧ z.2∈interior (firstContracting b)}
  let B : Set Torus := {z | backPhaseOrbit p z.1 (m+1)∈J ∧ z.2∈interior (firstExpanding b)}
  let O := (F^[m-1]) '' A ∩ (F.symm^[m+1]) '' B
  have hoA : IsOpen A := (hoJ.preimage (continuous_fst.add continuous_const)).inter
    (isOpen_interior.preimage continuous_snd)
  have hoB : IsOpen B := (hoJ.preimage (continuous_fst.sub continuous_const)).inter
    (isOpen_interior.preimage continuous_snd)
  have ho : IsOpen O := (iterate_open F _ _ hoA).inter (iterate_open F.symm _ _ hoB)
  have hsub : O⊆criticalOverlap b p J m :=
    inter_subset_inter (image_mono (fun _ hz => ⟨hz.1,interior_subset hz.2⟩))
      (image_mono (fun _ hz => ⟨hz.1,interior_subset hz.2⟩))
  have hA : firstForwardCenterSeed p m θ∈A :=
    ⟨by simpa [firstForwardCenterSeed,phaseOrbit,backPhaseOrbit] using hu,
      firstContracting_half_interior b hb⟩
  have hB : firstBackwardCenterSeed p m θ∈B :=
    ⟨by simpa [firstBackwardCenterSeed,phaseOrbit,backPhaseOrbit] using hu,
      firstExpanding_zero_interior b (by linarith)⟩
  have hmatch : F z=w := by
    apply Prod.ext
    · change z.1+(α:UnitAddCircle)=w.1
      simp only [z,w,firstForwardCenter_phase,firstBackwardCenter_phase,p]
    · rw [forwardStripCurve_eq_iterate,backwardStripCurve_eq_iterate] at he
      change (F ((F^[m-1]) (forwardPhaseSeed p m θ ((1/2:ℝ):UnitAddCircle)))).2=
        ((F.symm^[m]) (backwardPhaseSeed p m θ 0)).2
      rw [← iterate_succ_apply' (F : Torus→Torus) (m-1)
        (forwardPhaseSeed p m θ ((1/2:ℝ):UnitAddCircle)),show (m-1).succ=m by omega]
      exact he
  have hz : z∈O := by
    refine ⟨⟨_,hA,rfl⟩,⟨_,hB,?_⟩⟩
    rw [iterate_succ_apply']
    change F.symm w=z
    rw [← hmatch,F.symm_apply_apply]
  exact interior_maximal (image_mono hsub) (isOpenMap_fst _ ho)
    ⟨z,hz,firstForwardCenter_phase p m θ⟩

/-- An adjacent overlap crosses genuinely inside its parent interval.
Only small real charts, strict seed orientation of the forward leg,
and the two signed bracketing equations from the parent are needed. -/
theorem criticalStrip_center_crossing (b α τ : ℝ) (a : Pos) (hb₁ : 1 < b)
    (m : ℕ) (hm : 0 < m) (J : Set UnitAddCircle) (hoJ : IsOpen J)
    (l r : ℝ) (hlr : l < r) (i : InitialArcLabel) (Lo Hi : ℝ→ℝ)
    (hor : if i.2=true then Hi l=0 ∧ Lo r=0 else Lo l=0 ∧ Hi r=0)
    (hParent : ∀ u∈Ioo l r, (u:UnitAddCircle)∈J)
    (hbracket : ∀ u∈Icc l r, ∀ {x : UnitAddCircle}, x∈firstContracting b →
      Lo u ≤ firstStripGraphDifference α a id (fun _ => τ) x 0 m u ∧
      firstStripGraphDifference α a id (fun _ => τ) x 0 m u ≤ Hi u)
    (hsmall : ∀ u∈Icc l r, ∀ {x : UnitAddCircle}, x∈firstContracting b →
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) 0 m u) 0 < 1/4) :
    ∃ u∈Ioo l r, (u:UnitAddCircle)∈interior (Prod.fst '' criticalOverlap b (α,a,τ) J m) := by
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,a,τ)
  let x₀ : UnitAddCircle := ((1/2:ℝ):UnitAddCircle)
  let y₀ : UnitAddCircle := 0
  let G (x : UnitAddCircle) (u : ℝ) :=
    firstStripGraphDifference α a id (fun _ => τ) x y₀ m u
  let g := G x₀
  have hC := firstScale_arc_realization b hb₁
  let c := halfAngleCut b⁻¹
  have hcut : c < 1/2 := by
    have hi := (inv_lt_one₀ hb₀).mpr hb₁
    exact (div_lt_iff₀ Real.pi_pos).mpr (by linarith only [Real.arcsin_lt_pi_div_two.mpr hi])
  have hcc : c ≤ 1-c := by linarith only [hcut]
  have hx₀ : x₀∈firstContracting b := interior_subset (firstContracting_half_interior b hb₁)
  have hstrict (u : ℝ) (hu : u∈Icc l r) :
      G (c:UnitAddCircle) u < g u ∧ g u < G ((1-c:ℝ):UnitAddCircle) u := by
    let Q (s : ℝ) := firstForwardStripCurve α a id (fun _ => τ) (s:UnitAddCircle) m u
    have hD (s : ℝ) (hs : s∈Icc c (1-c)) :
        ∃ d>0, HasDerivAt (fun v => smallAngleLift (Q v)) d s := by
      let θ : UnitAddCircle := ((u-((m-1:ℕ):ℝ)*α:ℝ):UnitAddCircle)
      have ha := fiberJacobian_hasAngularDeriv p θ m s
      have hQ : HasCircleDerivAt Q (fiberJacobian p θ m s) s := ha
      have hcan : (s:UnitAddCircle)∈firstContracting b := hC.2 ▸ ⟨s,hs,rfl⟩
      exact ⟨_,fiberJacobian_pos p θ m s,hQ.smallAngleLift (hsmall u hu hcan).1⟩
    have hmono : StrictMonoOn (fun v => smallAngleLift (Q v)) (Icc c (1-c)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun s hs => (hD s hs).choose_spec.2.continuousAt.continuousWithinAt)
        (fun s hs => (hD s (interior_subset hs)).choose_spec.2.deriv.symm ▸
          (hD s (interior_subset hs)).choose_spec.1)
    have hcr : (1/2:ℝ) < 1-c := by linarith only [hcut]
    have hx : (1/2:ℝ)∈Icc c (1-c) := ⟨hcut.le,hcr.le⟩
    exact ⟨sub_lt_sub_right (hmono (left_mem_Icc.mpr hcc) hx hcut) _,
      sub_lt_sub_right (hmono hx (right_mem_Icc.mpr hcc) hcr) _⟩
  have hsign (u : ℝ) (hu : u∈Icc l r) : Lo u < g u ∧ g u < Hi u := by
    have hleft : (c:UnitAddCircle)∈firstContracting b :=
      hC.2 ▸ ⟨c,left_mem_Icc.mpr hcc,rfl⟩
    have hright : ((1-c:ℝ):UnitAddCircle)∈firstContracting b :=
      hC.2 ▸ ⟨1-c,right_mem_Icc.mpr hcc,rfl⟩
    exact ⟨(hbracket u hu hleft).1.trans_lt (hstrict u hu).1,
      (hstrict u hu).2.trans_le (hbracket u hu hright).2⟩
  have hlc : l∈Icc l r := left_mem_Icc.mpr hlr.le
  have hrc : r∈Icc l r := right_mem_Icc.mpr hlr.le
  let H (u : ℝ) := orientedStripDifference i (g u)
  have hcg : Continuous g := firstStripGraphDifference_continuous_at_fixed_twist α τ a x₀ y₀ m
  have hcont : Continuous H := by
    by_cases hh : i.2=true
    · simpa only [H,orientedStripDifference,if_pos hh] using hcg
    · simpa only [H,orientedStripDifference,if_neg hh] using hcg.neg
  have hLR : H l < 0 ∧ 0 < H r := by
    by_cases hh : i.2=true
    · rw [if_pos hh] at hor
      change Hi l=0 ∧ Lo r=0 at hor
      simp only [H,orientedStripDifference,if_pos hh]
      exact ⟨(hsign l hlc).2.trans_eq hor.1,hor.2.symm.trans_lt (hsign r hrc).1⟩
    · rw [if_neg hh] at hor
      change Lo l=0 ∧ Hi r=0 at hor
      simp only [H,orientedStripDifference,if_neg hh]
      exact ⟨neg_neg_of_pos (hor.1.symm.trans_lt (hsign l hlc).1),
        neg_pos.mpr ((hsign r hrc).2.trans_eq hor.2)⟩
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc hlr.le hcont.continuousOn
    (show (0:ℝ)∈Icc (H l) (H r) from ⟨hLR.1.le,hLR.2.le⟩)
  have huS : u∈Ioo l r :=
     ⟨lt_of_le_of_ne hu.1 (fun h => hLR.1.ne (h ▸ hz)),
      lt_of_le_of_ne hu.2 (fun h => hLR.2.ne' (h ▸ hz))⟩
  have hzg : g u=0 := by
    by_cases hh : i.2=true
    · simpa only [H,orientedStripDifference,if_pos hh] using hz
    · simpa only [H,orientedStripDifference,if_neg hh,neg_eq_zero] using hz
  obtain ⟨hF,hB⟩ := hsmall u hu hx₀
  have hC' := (smallAngleLift_exact hF le_rfl).1
  have hE' := (smallAngleLift_exact hB le_rfl).1
  have hEq := congrArg ((↑) : ℝ→UnitAddCircle) (sub_eq_zero.mp hzg)
  rw [hC',hE'] at hEq
  exact ⟨u,huS,interior_center_match_mem_overlap b α τ a hb₁ J hoJ hm (hParent u huS) hEq⟩

/-- Each component of I₁ contains a crossing of the actual next
strips. Nesting gives weak signs at the two ends, and positive
seed derivatives make the long center curve signs strict. -/
theorem secondHigherCritical_meets_first_component (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
      (secondHigherCritical b p M m ∩ initialArc (initialBandRadius b) τ i).Nonempty := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := firstHigherArcLift b p M i
  let l := sInf S
  let r := sSup S
  let y₀ : UnitAddCircle := 0
  let G (x : UnitAddCircle) (u : ℝ) :=
    firstStripGraphDifference α a id (fun _ => τ) x y₀ m u
  let Lo := firstStripLowerDiff b α a id (fun _ => τ) M
  let Hi := firstStripUpperDiff b α a id (fun _ => τ) M
  intro hc
  obtain ⟨hS,hlr⟩ := firstHigherArcLift_eq_Ioo b α τ hb hτ hM hNR i
  change S=Ioo l r at hS
  have hSc : closure S=Icc l r := by
    rw [hS,closure_Ioo (ne_of_lt hlr)]
  have hnC : ∀ u∈closure S, (u:UnitAddCircle)∈firstCritical b τ := by
    intro u hu
    have hj := firstHigherArcLift_closure_subset b α τ hb hτ hM hNR i hu
    rw [firstCritical_four_arcs b τ hb hτ]
    exact mem_iUnion.mpr ⟨i,u,hj,rfl⟩
  have hy₀ : y₀∈firstExpanding b := interior_subset (firstExpanding_zero_interior b hb₀)
  have hbracket (u : ℝ) (hu : u∈closure S) {x : UnitAddCircle} (hx : x∈firstContracting b) :
      Lo u ≤ G x u ∧ G x u ≤ Hi u := by
    obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ hM hm.le u x y₀
    obtain ⟨hx',hy'⟩ := secondStrip_splitFibers_mem_on_closure b p hb₁ hm hM hc i hu hx hy₀
    unfold G firstStripGraphDifference
    rw [hF,hB]
    exact firstStrip_difference_between_extremes b α τ hb hτ hM hNR (hnC u hu) hx' hy'
  have hsmall (u : ℝ) (hu : u∈closure S) {x : UnitAddCircle} (hx : x∈firstContracting b) :
      dist (firstForwardStripCurve α a id (fun _ => τ) x m u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y₀ m u) 0 < 1/4 := by
    obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ hM hm.le u x y₀
    obtain ⟨hx',hy'⟩ := secondStrip_splitFibers_mem_on_closure b p hb₁ hm hM hc i hu hx hy₀
    rw [hF,hB]
    exact ⟨firstForwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hx' hM hτ (hnC u hu) hNR,
      firstBackwardStripCurve_dist_zero_lt b hb hb₀ α id (fun _ => τ) hy' M (hnC u hu) hNR⟩
  have hor := (firstHigherArcLift_endpoints_extreme_roots b α τ hb hτ hM hNR i).2
  obtain ⟨u,hu,hu'⟩ := criticalStrip_center_crossing b α τ a hb₁ m (by omega)
    (firstHigherCritical b p M) isOpen_interior l r hlr i Lo Hi hor
    (fun u hu => (show u∈S from hS.symm ▸ hu).2)
    (fun u hu _ hx => hbracket u (hSc.symm ▸ hu) hx)
    (fun u hu _ hx => hsmall u (hSc.symm ▸ hu) hx)
  exact ⟨(u:UnitAddCircle),hu',u,(show u∈S from hS.symm ▸ hu).1,rfl⟩

#print axioms criticalStrip_center_crossing
#print axioms secondHigherCritical_meets_first_component

end
end AutonomousStrange.BaseProjective
