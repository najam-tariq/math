import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledBandCrossings
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCrossingTransport

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped BigOperators Topology
noncomputable section

/-- A point of a critical lift has a probe interval next to it,
even when it is close to an endpoint. -/
theorem probe_near_lift_point {l r u e : ℝ} (hu : u∈Ioo l r) (he : 0<e)
    (hw : 4*e ≤ r-l) :
    ∃ v w : ℝ, Ioo v w⊆Ioo l r ∧ e ≤ w-v ∧ ∀ x∈Ioo v w, |x-u| ≤ e := by
  by_cases h : u-e≥l
  · refine ⟨u-e,u,?_,by linarith,?_⟩
    · intro x hx
      exact ⟨h.trans_lt hx.1,hx.2.trans hu.2⟩
    · intro x hx
      exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2,he]⟩
  · refine ⟨l,l+e,?_,by linarith,?_⟩
    · intro x hx
      exact ⟨hx.1,hx.2.trans_le (by linarith only [he,hw])⟩
    · intro x hx
      have hl : l<u := hu.1
      exact abs_le.mpr ⟨by linarith only [h,hx.1],by linarith only [hl,hx.2]⟩

private theorem scheduled_transport_error_le (b : ℝ) (hb : 1<b) (n s : ℕ) (h : 64*n ≤ s) :
    b^(5*n)*((b⁻¹)^(s/2)/2+4*Real.pi*criticalProbeLength b n) ≤
      (1/2+expandingHalfWidth b/2)*(b⁻¹)^(3*n) := by
  have hb₀ : 0<b := by linarith
  have hb₁ : 1 ≤ b := hb.le
  have hExp (k : ℕ) (hk : 8*n ≤ k) : b^(5*n)*(b⁻¹)^k ≤ (b⁻¹)^(3*n) := by
    calc
      _ ≤ b^(5*n)*(b⁻¹)^(5*n+3*n) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb₁) (by omega)) (by positivity)
      _ = _ := by rw [pow_add,←mul_assoc,←mul_pow,mul_inv_cancel₀ hb₀.ne',one_pow,one_mul]
  have he : 0 ≤ expandingHalfWidth b := (expandingHalfWidth_pos b hb).le
  have h₁ := mul_le_mul_of_nonneg_left (hExp (s/2) (by omega)) (show (0:ℝ) ≤ 1/2 by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left (hExp (8*n) le_rfl) (show 0 ≤ expandingHalfWidth b/2 by positivity)
  rw [criticalProbeLength_eq]
  have heq : 4*Real.pi*(expandingHalfWidth b/(8*Real.pi)*(b⁻¹)^(8*n)) =
      expandingHalfWidth b/2*(b⁻¹)^(8*n) := by
    field_simp
    <;> ring
  rw [heq]
  linarith only [h₁,h₂]

set_option maxHeartbeats 1400000 in
/-- At each sufficiently late component, the actual forward
orbit from a clean contracting start approaches every fiber in
the expanding band after the two verified returns. The error
tends to zero on the same path. -/
theorem ScheduledLayer.path_approaches_expanding_band {b α σ : ℝ} {hb : 0<b} {c : ℝ}
    {A S M L : ℕ} (P : ScheduleParameters b α σ c A S)
    (X : ScheduledLayer b α hb c A M L 0) {τ : ℝ}
    (path : (j : ℕ)→Fin (X.run P j).count)
    (hPath : ∀ j, τ∈((X.run P j).interval (path j)).carrier)
    (hNext : ∀ j, ((X.run P j).interval (path j)).state.IsChild
      ((X.run P (j+1)).interval (path (j+1))).state) :
    let D (j : ℕ) := ((X.run P j).interval (path j)).state
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ᵐ ξ ∂(volume : Measure UnitAddCircle), ξ∉X.allBaseExclusions P path τ →
      ∀ x∈firstContracting b, ∀ᶠ j in atTop, ∀ i : InitialArcLabel, ∀ y∈firstExpanding b,
        ∃ u∈Ioo ((D j).history.motion.arcs.left i τ) ((D j).history.motion.arcs.right i τ),
          ∃ k : ℕ, dist (((baseReturn p)^[k]) (ξ,x)) (backwardPhaseSeed p (D j).next (u:UnitAddCircle) y) ≤
            (1/2+expandingHalfWidth b/2)*(b⁻¹)^(3*(D j).next) := by
  dsimp only
  let D (j : ℕ) := ((X.run P j).interval (path j)).state
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  let F := baseReturn p
  filter_upwards [X.path_late_actual_seed_visits P path hPath hNext] with ξ hξ hξ' x hx
  filter_upwards [hξ hξ' x hx] with j hVisits i y hy
  let n := (D j).next
  let s := (D (j+1)).next
  let l := (D j).history.motion.arcs.left i τ
  let r := (D j).history.motion.arcs.right i τ
  let J := Ioo l r
  let e := criticalProbeLength b n
  have relation : (D j).IsChild (D (j+1)) := hNext j
  have hE := (D (j+1)).history.stage τ (hPath (j+1))
  rw [relation.previous_eq,relation.parent_eq,relation.split_eq] at hE
  have hLower := (squareHorizon_return_lower A j P.horizon).trans (D j).time.1
  have hH : 0<squareHorizon A j := by unfold squareHorizon; have := P.horizon; positivity
  have hn : 0<n := by change 32*squareHorizon A j ≤ n at hLower; omega
  have hns : n<s := by simpa only [relation.split_eq] using (D (j+1)).increasing
  have hRatio := (D (j+1)).ratios.trans (scheduledRatioBudget_le (j+1))
  have hTail : 60*(∑ i, ((D (j+1)).size i+2)) ≤ s := by
    rw [relation.size_eq,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc]
    have hEq : Fin.last (3+(j+1))=Fin.last (3+j+1) := rfl
    rw [hEq,Fin.snoc_last]
    have hNextTime : 32*squareHorizon A (j+1) ≤ s :=
      (squareHorizon_return_lower A (j+1) P.horizon).trans (D (j+1)).time.1
    exact (scheduled_mark_budget P.horizon (D j).time (D j).total).trans ((by omega : _ ≤ _).trans hNextTime)
  have hs64 : 64*n ≤ s := by
    have hK : 1 ≤ scaleGapMultiplier j := by unfold scaleGapMultiplier; exact Nat.succ_le_of_lt (by positivity)
    have hOld : 2*n ≤ squareHorizon A (j+1) :=
      (Nat.mul_le_mul_right n (by omega : 2 ≤ 2*scaleGapMultiplier j)).trans (D j).time.2
    have hNew : 32*squareHorizon A (j+1) ≤ s :=
      (squareHorizon_return_lower A (j+1) P.horizon).trans (D (j+1)).time.1
    omega
  obtain ⟨u,hu,hCross⟩ :=
    (D j).history.long_forward_crosses_short_backward P.base hn hns (hPath j) i hx hy hE
  obtain ⟨he,hew,hHit⟩ := hVisits i
  obtain ⟨a,b',hab,hab',hNear⟩ := probe_near_lift_point hu he hew
  obtain ⟨k,hk,hPhase⟩ := (hHit a b' hab hab').exists
  obtain ⟨v,hv,hv'⟩ := hPhase
  change (v:UnitAddCircle)=phaseOrbit p ξ k+(s-1) • (α:UnitAddCircle) at hv'
  let z := (F^[k]) (ξ,x)
  have hy' : z.2∈firstContracting b := hk.2
  have hz : forwardPhaseSeed p s (v:UnitAddCircle) z.2=z := by
    refine Prod.ext ?_ ?_
    · change backPhaseOrbit p (v:UnitAddCircle) (s-1)=((F^[k]) (ξ,x)).1
      rw [baseReturn_first_iterate,hv']
      change phaseOrbit p ξ k+(s-1) • (α:UnitAddCircle)-(s-1) • (α:UnitAddCircle)=phaseOrbit p ξ k
      exact add_sub_cancel_right _ _
    · rfl
  have hJ (u : ℝ) (hu : u∈J) : (u:UnitAddCircle)∈(D j).current τ := by
    rw [(D j).history.motion.cover (hPath j)]
    exact mem_iUnion.mpr ⟨i,u,hu,rfl⟩
  have hChart (u : ℝ) (hu : u∈J) :
      dist (firstForwardStripCurve α (scaleAnisotropy b hb) id (fun _ => τ) x s u) 0<1/4 := by
    have hy₀ : (0:UnitAddCircle)∈firstExpanding b := interior_subset (firstExpanding_zero_interior b hb)
    exact (TerminalOverlapStage.curves_chart_on_closure b α τ P.base hn hns.le hJ hE
      ((D j).history.motion.chart τ (hPath j) i) u (subset_closure hu) x hx 0 hy₀).1
  have hnz : 0<s := hn.trans hns
  have hErr := TerminalOverlapStage.transport_seed_error (n := n) b α τ P.base hb hnz
    hRatio hTail hx hy' (show Convex ℝ J from convex_Ioo _ _) hJ hE hChart u hu v (hab hv)
  rw [hz,hCross] at hErr
  have hNum := scheduled_transport_error_le b (by have := P.base; linarith) n s hs64
  have hErr' : dist ((F^[s+n]) z) (backwardPhaseSeed p n (u:UnitAddCircle) y) ≤
      b^(5*n)*((b⁻¹)^(s/2)/2+4*Real.pi*e) := hErr.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hNear v hv) (by positivity)))
      (by positivity))
  exact ⟨u,hu,s+n+k,by rw [iterate_add_apply]; exact hErr'.trans hNum⟩

#print axioms probe_near_lift_point
#print axioms ScheduledLayer.path_approaches_expanding_band

end
end AutonomousStrange.BaseProjective
