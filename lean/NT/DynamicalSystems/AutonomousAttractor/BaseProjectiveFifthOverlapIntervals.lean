import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthSplitInterior
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveNestedIntervalStep

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- Every actual fifth graph difference lies strictly between the
shorter fourth extremes on the closed fourth lift. -/
theorem fifthStrip_diff_strictly_inside_short_extremes (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r) (i : InitialArcLabel)
    {u : ℝ} {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let g := firstStripGraphDifference α a id (fun _ => τ) x y r u
    FifthOverlapOrbitControl b p M m n q r L H Q P → u∈closure (fourthHigherArcLift b p M m n q i) →
    firstStripLowerDiff b α a id (fun _ => τ) q u < g ∧
      g < firstStripUpperDiff b α a id (fun _ => τ) q u := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  have hq₀ : 0 < q := by omega
  have hx' := fifthForwardSplit_mem_interior_on_parentClosure b α τ hb hq₀ hr i hx hc hu
  have hy' := (fifthStrip_splitFibers_mem_on_closure b p (by linarith) hc i hu hx hy).2
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ hq₀ hr.le u x y
  unfold firstStripGraphDifference
  rw [hF,hB]
  exact strip_difference_strict_of_forward_interior b α τ a (by linarith)
    (fun x hx y hy => fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i hx hy hc.earlier
      (closure_mono inter_subset_left hu)) hx' hy'

def fifthRawHigherArcLift (b : ℝ) (p : Parameter) (M m n q r : ℕ) (i : InitialArcLabel) : Set ℝ :=
  fourthHigherArcLift b p M m n q i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' fifthOverlap b p M m n q r)

def fifthHigherArcLift (b : ℝ) (p : Parameter) (M m n q r : ℕ) (i : InitialArcLabel) : Set ℝ :=
  fourthHigherArcLift b p M m n q i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' fifthHigherCritical b p M m n q r

theorem fifthHigherArcLift_eq_interior (b : ℝ) (p : Parameter) (M m n q r : ℕ) (i : InitialArcLabel) :
    fifthHigherArcLift b p M m n q r i=interior (fifthRawHigherArcLift b p M m n q r i) := by
  have hq : IsOpenMap ((↑) : ℝ→UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  have ho : IsOpen (fourthHigherArcLift b p M m n q i) :=
    by rw [fourthHigherArcLift_eq_interior]; exact isOpen_interior
  unfold fifthHigherArcLift fifthRawHigherArcLift fifthHigherCritical
  rw [hq.preimage_interior_eq_interior_preimage (AddCircle.continuous_mk' 1),interior_inter,ho.interior_eq]

/-- The actual fifth base region has a single nonempty interval
inside each parent. Its endpoints are the indicated extreme roots,
strictly in the parent interior. -/
theorem fifthHigherArcLift_geometry (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := fourthHigherArcLift b p M m n q i
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    ∃ l uR, l∈S ∧ uR∈S ∧ l < uR ∧
      fifthRawHigherArcLift b p M m n q r i=Icc l uR ∧ fifthHigherArcLift b p M m n q r i=Ioo l uR ∧
      secondOrientedUpper b α a τ r i l=0 ∧ secondOrientedLower b α a τ r i uR=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := fourthHigherArcLift b p M m n q i
  let J := fourthHigherCritical b p M m n q
  intro hc
  have hL' : 80*(M+2) ≤ L+1 := by omega
  have hq₀ : 0 < q := by omega
  obtain ⟨s₀,t₀,_,_,hqz,_,hS,hleft,hright⟩ := fourthHigherArcLift_geometry b α τ hb hτ
    hM hm hn hq hL' hH hQ i hc.earlier
  change S=Ioo s₀ t₀ at hS
  have hSc : closure S=Icc s₀ t₀ := by rw [hS,closure_Ioo (ne_of_lt hqz)]
  have hor : if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) q s₀=0 ∧
      firstStripLowerDiff b α a id (fun _ => τ) q t₀=0
    else firstStripLowerDiff b α a id (fun _ => τ) q s₀=0 ∧
      firstStripUpperDiff b α a id (fun _ => τ) q t₀=0 := by
    by_cases hi : i.2=true
    · simpa only [if_pos hi,secondOrientedUpper,secondOrientedLower] using And.intro hleft hright
    · simpa only [if_neg hi,secondOrientedUpper,secondOrientedLower,neg_eq_zero] using
        And.intro hleft hright
  have hF (u : ℝ) (hu : u∈Icc s₀ t₀) (x : UnitAddCircle) (hx : x∈firstContracting b) :
      forwardSplitFiber p q r (u:UnitAddCircle) x∈interior (firstContracting b) :=
    fifthForwardSplit_mem_interior_on_parentClosure b α τ hb hq₀ hr i hx hc (hSc.symm ▸ hu)
  have hB (u : ℝ) (hu : u∈Icc s₀ t₀) (y : UnitAddCircle) (hy : y∈firstExpanding b) :
      backwardSplitFiber p q r (u:UnitAddCircle) y∈firstExpanding b := by
    have hx := interior_subset (firstContracting_half_interior b (by linarith))
    exact (fifthStrip_splitFibers_mem_on_closure b p (by linarith) hc i
      (hSc.symm ▸ hu) hx hy).2
  have hShort (u : ℝ) (hu : u∈Icc s₀ t₀) (x : UnitAddCircle) (hx : x∈firstContracting b)
      (y : UnitAddCircle) (hy : y∈firstExpanding b) :
      dist (firstForwardStripCurve α a id (fun _ => τ) x q u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y q u) 0 < 1/4 := by
    have huC : u∈closure S := hSc.symm ▸ hu
    exact fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i hx hy hc.earlier
      (closure_mono inter_subset_left huC)
  have hJ (u : ℝ) (hu : u∈Ioo s₀ t₀) : (u:UnitAddCircle)∈J := (show u∈S from hS.symm ▸ hu).2
  have hout := criticalOverlap_interval_of_parent_strips b α τ a hb J isOpen_interior hq₀ hr i hqz
    hJ hShort hF hB hor (fun x hx y hy u hu v hv huv => by
      have huS : u∈S := hS.symm ▸ hu
      have hvS : v∈S := hS.symm ▸ hv
      have hd := fifthStrip_difference_oriented_expand b α τ hb hτ hM hm hn hq hr hL hH hQ hP i hx hy hc
        u huS v hvS huv.le
      exact sub_pos.mp ((mul_pos (by positivity : 0 < Real.pi/4) (sub_pos.mpr huv)).trans_le hd))
  simpa only [←hS,fifthRawHigherArcLift,fifthHigherArcLift,fifthOverlap,fifthHigherCritical] using hout

#print axioms fifthStrip_diff_strictly_inside_short_extremes
#print axioms fifthHigherArcLift_eq_interior
#print axioms fifthHigherArcLift_geometry

end
end AutonomousStrange.BaseProjective
