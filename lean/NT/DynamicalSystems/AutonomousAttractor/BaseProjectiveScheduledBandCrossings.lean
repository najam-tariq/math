import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCleanStartMeasure

namespace AutonomousStrange.BaseProjective

open Set Function
open scoped Topology
noncomputable section

set_option maxHeartbeats 850000 in
/-- A fiber in the longer forward strip crosses every point of
the shorter inverse strip across the current lifted component.
This uses the shorter extreme equations at the two endpoints and
strict entry of the longer forward leg at the shorter split. -/
theorem MovingTerminalHistory.long_forward_crosses_short_backward
    {b α : ℝ} {hb₀ : 0 < b} {U : Set ℝ}
    {N : ℕ} [NeZero N] {level : ℝ→Fin N→Set UnitAddCircle} {size horizon : Fin N→ℕ}
    {previous parent current : ℝ→Set UnitAddCircle} {split n s : ℕ}
    (D : MovingTerminalHistory b α hb₀ U level size horizon previous parent current split n)
    (hb : 24 ≤ b) (hn : 0 < n) (hns : n < s)
    {τ : ℝ} (hτ : τ∈U) (i : InitialArcLabel)
    {κ : Type*} [LinearOrder κ] [OrderBot κ] [Fintype κ]
    {marks : κ→Set UnitAddCircle} {sizes horizons : κ→ℕ}
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b hb₀
    let p : Parameter := (α,a,τ)
    TerminalOverlapStage b p marks sizes horizons (parent τ) (current τ) n s →
    ∃ u∈Ioo (D.motion.arcs.left i τ) (D.motion.arcs.right i τ),
      ((baseReturn p)^[s+n]) (forwardPhaseSeed p s (u:UnitAddCircle) x)=backwardPhaseSeed p n (u:UnitAddCircle) y := by
  dsimp only
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let F := baseReturn p
  let l := D.motion.arcs.left i τ
  let r := D.motion.arcs.right i τ
  let J := Ioo l r
  let G (u : ℝ) := firstForwardStripCurve α a id (fun _ => τ) x s u
  let H (u : ℝ) := firstBackwardStripCurve α a id (fun _ => τ) y n u
  let f (u : ℝ) := smallAngleLift (G u)-smallAngleLift (H u)
  let g (u : ℝ) := orientedStripDifference i (f u)
  intro E
  have hb₁ : 1 < b := by linarith
  have hlr : l<r := (D.motion.arcs.endpoints τ hτ i).1
  have hJ (u : ℝ) (hu : u∈J) : (u:UnitAddCircle)∈current τ := by
    rw [D.motion.cover hτ]
    exact mem_iUnion.mpr ⟨i,u,hu,rfl⟩
  have hChart (u : ℝ) (hu : u∈closure J) := D.motion.chart τ hτ i u hu
  have hMix : ∃ h : ℕ, ∃ ε>0, mixedSeedGap (closure (current τ)) (firstCritical b τ)
      (α:UnitAddCircle) h n ε := by
    let S := (D.stage τ hτ).scheme
    obtain ⟨ε,hε,h⟩ := S.initialWindow ⊥
    rw [S.initial] at h
    exact ⟨size ⊥,ε/2,half_pos hε,
      mixedSeedGap.mono_left (closure_mono (D.current_subset hτ)) (mixedSeedGap.closure_left hε h)⟩
  obtain ⟨h,ε,hε,hMix⟩ := hMix
  have hSplit (u : ℝ) (hu : u∈closure J) :
      forwardSplitFiber p n s (u:UnitAddCircle) x∈interior (firstContracting b) :=
    TerminalOverlapStage.forwardSplit_interior b α τ hb hn hns hJ hε hMix E u hu x hx
  have hFactor (u : ℝ) : G u=firstForwardStripCurve α a id (fun _ => τ)
      (forwardSplitFiber p n s (u:UnitAddCircle) x) n u :=
    (secondStripCurves_factor α a τ hn hns.le u x y).1
  have hSmall (u : ℝ) (hu : u∈closure J) : dist (G u) 0<1/4 ∧ dist (H u) 0<1/4 := by
    rw [hFactor u]
    exact hChart u hu _ (interior_subset (hSplit u hu)) y hy
  let lo := firstStripLowerDiff b α a id (fun _ => τ) n
  let hi := firstStripUpperDiff b α a id (fun _ => τ) n
  have hBracket (u : ℝ) (hu : u∈closure J) : lo u<f u ∧ f u<hi u := by
    unfold f
    rw [hFactor u]
    exact strip_difference_strict_of_forward_interior b α τ a hb₁ (hChart u hu) (hSplit u hu) hy
  obtain ⟨hL,hR⟩ := D.motion.roots τ hτ i
  change secondOrientedUpper b α a τ n i l=0 at hL
  change secondOrientedLower b α a τ n i r=0 at hR
  have hl : l∈closure J := by rw [show J=Ioo l r from rfl,closure_Ioo hlr.ne]; exact left_mem_Icc.mpr hlr.le
  have hr : r∈closure J := by rw [show J=Ioo l r from rfl,closure_Ioo hlr.ne]; exact right_mem_Icc.mpr hlr.le
  have hSigns : g l<0 ∧ 0<g r := by
    by_cases sign : i.2=true
    · simp only [secondOrientedUpper,if_pos sign] at hL
      simp only [secondOrientedLower,if_pos sign] at hR
      simp only [g,orientedStripDifference,if_pos sign]
      exact ⟨(hBracket l hl).2.trans_eq hL,hR.symm.trans_lt (hBracket r hr).1⟩
    · simp only [secondOrientedUpper,if_neg sign,neg_eq_zero] at hL
      simp only [secondOrientedLower,if_neg sign,neg_eq_zero] at hR
      simp only [g,orientedStripDifference,if_neg sign]
      exact ⟨neg_neg_of_pos (hL.symm.trans_lt (hBracket l hl).1),
        neg_pos.mpr ((hBracket r hr).2.trans_eq hR)⟩
  have hG : Continuous G := by
    have he : G=fun u : ℝ => ((F^[s]) (forwardPhaseSeed p s (u:UnitAddCircle) x)).2 :=
      funext (forwardStripCurve_eq_iterate α a τ x s)
    rw [he]
    exact continuous_snd.comp ((F.continuous.iterate _).comp
      (((AddCircle.continuous_mk' (1:ℝ)).sub continuous_const).prodMk continuous_const))
  have hH : Continuous H := by
    have he : H=fun u : ℝ => ((F.symm^[n]) (backwardPhaseSeed p n (u:UnitAddCircle) y)).2 :=
      funext (backwardStripCurve_eq_iterate α a τ y n)
    rw [he]
    exact continuous_snd.comp ((F.symm.continuous.iterate _).comp
      (((AddCircle.continuous_mk' (1:ℝ)).add continuous_const).prodMk continuous_const))
  have hf : Continuous f := (smallAngleLift_continuous.comp hG).sub (smallAngleLift_continuous.comp hH)
  have hg : Continuous g := by
    unfold g orientedStripDifference
    split
    · exact hf
    · exact hf.neg
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hlr.le hg.continuousOn
    (show (0:ℝ)∈Icc (g l) (g r) from ⟨hSigns.1.le,hSigns.2.le⟩)
  have hu' : u∈J := ⟨lt_of_le_of_ne hu.1 (fun h => hSigns.1.ne (h ▸ he)),
    lt_of_le_of_ne hu.2 (fun h => hSigns.2.ne' (h ▸ he))⟩
  have hZero : f u=0 := by
    by_cases sign : i.2=true
    · simpa only [g,orientedStripDifference,if_pos sign] using he
    · simpa only [g,orientedStripDifference,if_neg sign,neg_eq_zero] using he
  obtain ⟨hGU,hHU⟩ := hSmall u (subset_closure hu')
  have hEq := congrArg ((↑) : ℝ→UnitAddCircle) (sub_eq_zero.mp hZero)
  change (smallAngleLift (G u):UnitAddCircle)=(smallAngleLift (H u):UnitAddCircle) at hEq
  rw [(smallAngleLift_exact hGU le_rfl).1,(smallAngleLift_exact hHU le_rfl).1] at hEq
  let z := forwardPhaseSeed p s (u:UnitAddCircle) x
  let w := backwardPhaseSeed p n (u:UnitAddCircle) y
  have hEq₂ : ((F^[s]) z).2=((F.symm^[n]) w).2 :=
    (forwardStripCurve_eq_iterate α a τ x s u).symm.trans
      (hEq.trans (backwardStripCurve_eq_iterate α a τ y n u))
  have hEq₁ : ((F^[s]) z).1=((F.symm^[n]) w).1 := by
    rw [baseReturn_first_iterate,baseReturn_symm_first_iterate]
    let ω := (α:UnitAddCircle)
    change ((u:UnitAddCircle)-(s-1) • ω)+s • ω=((u:UnitAddCircle)+(n+1) • ω)-n • ω
    have hsn : s=(s-1)+1 := by omega
    have hsω : s • ω=(s-1) • ω+ω := by nth_rw 1 [hsn]; rw [add_nsmul,one_nsmul]
    rw [hsω,add_nsmul,one_nsmul]
    abel
  refine ⟨u,hu',?_⟩
  change (F^[s+n]) z=w
  rw [add_comm s n,iterate_add_apply,Prod.ext hEq₁ hEq₂]
  exact F.right_inv.iterate n w

#print axioms MovingTerminalHistory.long_forward_crosses_short_backward

end
end AutonomousStrange.BaseProjective
