import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalStageInterval
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdClosure

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- A finite interval cover of the open parent gives a cover of
its closure by the images of the closed real lifts. -/
theorem covered_parent_closure_lifts (parent : Set UnitAddCircle)
    (left right : InitialArcLabel→ℝ) (hlt : ∀ i, left i < right i)
    (hcover : parent⊆⋃ i, ((↑) : ℝ→UnitAddCircle) '' Ioo (left i) (right i)) :
    closure parent⊆⋃ i, ((↑) : ℝ→UnitAddCircle) '' closure (Ioo (left i) (right i)) :=
  closure_subset_projected_lift_closures parent _ (fun i => by
    rw [closure_Ioo (hlt i).ne]
    exact isCompact_Icc) hcover

/-- Closing the actual parent introduces no additional projected
overlap. The strict split bars a graph zero at either parent end. -/
theorem TerminalOverlapStage.closed_parent_projection {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ}
    {previous parent : Set UnitAddCircle} {split next : ℕ} (hsp : 0 < split) (hn : split < next)
    (left right : InitialArcLabel→ℝ) (hlt : ∀ i, left i < right i)
    (hcover : parent⊆⋃ i, ((↑) : ℝ→UnitAddCircle) '' Ioo (left i) (right i))
    (hJ : ∀ i u, u∈Ioo (left i) (right i) → (u:UnitAddCircle)∈parent)
    {h : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hmix : mixedSeedGap (closure parent) (firstCritical b τ) (α:UnitAddCircle) h split ε) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    TerminalOverlapStage b p level size horizon previous parent split next →
    (∀ i, ∀ u∈closure (Ioo (left i) (right i)), ∀ x∈firstContracting b, ∀ y∈firstExpanding b,
      dist (firstForwardStripCurve α a id (fun _ => τ) x split u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y split u) 0 < 1/4) →
    (∀ i : InitialArcLabel, if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) split (left i)=0 ∧
      firstStripLowerDiff b α a id (fun _ => τ) split (right i)=0
      else firstStripLowerDiff b α a id (fun _ => τ) split (left i)=0 ∧
      firstStripUpperDiff b α a id (fun _ => τ) split (right i)=0) →
    Prod.fst '' criticalOverlap b p (closure parent) next ⊆
      Prod.fst '' criticalOverlap b p parent next := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  have hn₀ := hsp.trans hn
  intro hs hchart hEnds θ hθ
  have hθP : θ∈closure parent := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p _ next hz
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp (covered_parent_closure_lifts parent left right hlt hcover hθP)
  obtain ⟨x,hx,y,hy,hg⟩ := overlap_graph_zero_of_projection b α τ a (closure parent) hn₀ hθ
  let S := Ioo (left i) (right i)
  have huClosed : u∈Icc (left i) (right i) := closure_Ioo (hlt i).ne ▸ hu
  have hx' := TerminalOverlapStage.forwardSplit_interior b α τ hb hsp hn (hJ i) hε hmix hs u hu x hx
  have hy' := (hs.splitFibers_on_closure hb₁ (hJ i) hu hx hy).2
  obtain ⟨hf,hB⟩ := secondStripCurves_factor α a τ hsp hn.le u x y
  have hstrict : firstStripLowerDiff b α a id (fun _ => τ) split u <
        firstStripGraphDifference α a id (fun _ => τ) x y next u ∧
      firstStripGraphDifference α a id (fun _ => τ) x y next u <
        firstStripUpperDiff b α a id (fun _ => τ) split u := by
    unfold firstStripGraphDifference
    rw [hf,hB]
    exact strip_difference_strict_of_forward_interior b α τ a hb₁ (hchart i u hu) hx' hy'
  rw [hg] at hstrict
  have hEnds' := hEnds i
  have hleft : left i ≠ u := by
    intro he
    rw [← he] at hstrict
    by_cases hi : i.2=true
    · rw [if_pos hi] at hEnds'
      exact hstrict.2.ne' hEnds'.1
    · rw [if_neg hi] at hEnds'
      exact hstrict.1.ne hEnds'.1
  have hright : u ≠ right i := by
    intro he
    rw [he] at hstrict
    by_cases hi : i.2=true
    · rw [if_pos hi] at hEnds'
      exact hstrict.1.ne hEnds'.2
    · rw [if_neg hi] at hEnds'
      exact hstrict.2.ne' hEnds'.2
  have huS : u∈S := ⟨lt_of_le_of_ne huClosed.1 hleft,lt_of_le_of_ne huClosed.2 hright⟩
  refine (criticalOverlap_projection_iff_graph_zero b α τ a parent hn₀ (hJ i u huS) ?_).mpr
    ⟨x,hx,y,hy,hg⟩
  exact TerminalOverlapStage.curves_chart_on_closure b α τ hb hsp hn.le (hJ i) hs (hchart i) u hu

/-- Once each raw lift is an actual nondegenerate closed interval,
every raw projected phase is in the closure of the critical set. -/
theorem raw_projection_subset_closure_of_lifts
    (b : ℝ) (p : Parameter) (parent : Set UnitAddCircle) (next : ℕ)
    (left right : InitialArcLabel→ℝ)
    (hcover : parent⊆⋃ i, ((↑) : ℝ→UnitAddCircle) '' Ioo (left i) (right i))
    (hLifts : ∀ i, ∃ l r, l < r ∧
      Ioo (left i) (right i) ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹'
        (Prod.fst '' criticalOverlap b p parent next)=Icc l r ∧
      Ioo (left i) (right i) ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹'
        interior (Prod.fst '' criticalOverlap b p parent next)=Ioo l r) :
    Prod.fst '' criticalOverlap b p parent next ⊆ closure (interior (Prod.fst '' criticalOverlap b p parent next)) := by
  let P := Prod.fst '' criticalOverlap b p parent next
  intro θ hθ
  have hθP : θ∈parent := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p _ next hz
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp (hcover hθP)
  obtain ⟨l,r,hlr,hraw,hopen⟩ := hLifts i
  let S := Ioo (left i) (right i) ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' interior P
  have huRaw : u∈Ioo (left i) (right i) ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' P := ⟨hu,hθ⟩
  have huC : u∈closure S := by
    change S=Ioo l r at hopen
    rw [hopen,closure_Ioo hlr.ne,←hraw]
    exact huRaw
  exact closure_minimal (s := S)
    (show S⊆((↑) : ℝ→UnitAddCircle) ⁻¹' closure (interior P) from fun _ h => subset_closure h.2)
    (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) huC

#print axioms covered_parent_closure_lifts
#print axioms TerminalOverlapStage.closed_parent_projection
#print axioms raw_projection_subset_closure_of_lifts

end
end AutonomousStrange.BaseProjective
