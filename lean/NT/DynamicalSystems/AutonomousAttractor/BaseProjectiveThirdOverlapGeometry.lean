import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdStripWidths

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The third band estimates at time n−m give the exact split
fiber membership, including the closed ends of the second lift. -/
theorem thirdStrip_splitFibers_mem_on_closure (b : ℝ) (p : Parameter) {M m n L H : ℕ}
    (hb : 1 < b) (hc : ThirdOverlapOrbitControl b p M m n L H)
    (i : InitialArcLabel) {u : ℝ} (hu : u∈closure (secondHigherArcLift b p M m i))
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    forwardSplitFiber p m n (u:UnitAddCircle) x∈firstContracting b ∧
    backwardSplitFiber p m n (u:UnitAddCircle) y∈firstExpanding b := by
  apply splitFibers_mem_on_closure b p m n hb _ hu x y
  · intro v hv
    exact (hc.forward _ (forwardPhaseSeed_mem b p _ n hv.2 hx)).1
  · intro v hv
    exact (hc.backward _ (backwardPhaseSeed_mem b p _ n hv.2 hy)).1

/-- The actual third strips cross in the interior of each second
overlap component. The bracketing uses the actual shorter extremal
graphs at the two literal parent endpoints. -/
theorem thirdHigherCritical_meets_second_component (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 7*(M+2) ≤ L) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H →
    (thirdHigherCritical b p M m n ∩ (secondHigherCritical b p M m ∩
      initialArc (initialBandRadius b) τ i)).Nonempty := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := secondHigherArcLift b p M m i
  let J := secondHigherCritical b p M m
  let Lo := firstStripLowerDiff b α a id (fun _ => τ) m
  let Hi := firstStripUpperDiff b α a id (fun _ => τ) m
  intro hc
  obtain ⟨l,r,hl,hr,hlr,_,hS,hlz,hrz⟩ := secondHigherArcLift_geometry b α τ hb hτ hM hm hL i hc.earlier
  change S=Ioo l r at hS
  have hSc : closure S=Icc l r := by rw [hS,closure_Ioo (ne_of_lt hlr)]
  have hUp (u : ℝ) (hu : u∈Icc l r) : u∈closure (firstHigherArcLift b p M i) :=
    closure_mono (show S⊆firstHigherArcLift b p M i from inter_subset_left) (hSc.symm ▸ hu)
  have hsign : if i.2=true then Hi l=0 ∧ Lo r=0 else Lo l=0 ∧ Hi r=0 := by
    by_cases hi : i.2=true
    · rw [if_pos hi]
      exact ⟨by simpa only [secondOrientedUpper,if_pos hi,Hi] using hlz,
        by simpa only [secondOrientedLower,if_pos hi,Lo] using hrz⟩
    · rw [if_neg hi]
      exact ⟨by simpa only [secondOrientedUpper,if_neg hi,neg_eq_zero,Lo] using hlz,
        by simpa only [secondOrientedLower,if_neg hi,neg_eq_zero,Hi] using hrz⟩
  have hy : (0:UnitAddCircle)∈firstExpanding b :=
    interior_subset (firstExpanding_zero_interior b hb₀)
  have hbracket (u : ℝ) (hu : u∈Icc l r) {x : UnitAddCircle} (hx : x∈firstContracting b) :
      Lo u ≤ firstStripGraphDifference α a id (fun _ => τ) x 0 n u ∧
        firstStripGraphDifference α a id (fun _ => τ) x 0 n u ≤ Hi u := by
    obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < m) hn.le u x 0
    obtain ⟨hx',hy'⟩ := thirdStrip_splitFibers_mem_on_closure b p hb₁ hc i (hSc.symm ▸ hu) hx hy
    unfold firstStripGraphDifference
    rw [hF,hB]
    exact secondStrip_difference_between_extremes b α τ hb hτ hM hm i hx' hy' hc.earlier (hUp u hu)
  have hsmall (u : ℝ) (hu : u∈Icc l r) {x : UnitAddCircle} (hx : x∈firstContracting b) :
      dist (firstForwardStripCurve α a id (fun _ => τ) x n u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) 0 n u) 0 < 1/4 := by
    obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < m) hn.le u x 0
    obtain ⟨hx',hy'⟩ := thirdStrip_splitFibers_mem_on_closure b p hb₁ hc i (hSc.symm ▸ hu) hx hy
    rw [hF,hB]
    exact secondCurves_small_on_parentClosure b α τ hb hτ hM hm i hx' hy' hc.earlier (hUp u hu)
  obtain ⟨u,hu,hθ⟩ := criticalStrip_center_crossing b α τ a hb₁ n (by omega)
    J isOpen_interior l r hlr i Lo Hi hsign (fun u hu => (show u∈S from hS.symm ▸ hu).2) hbracket hsmall
  have huS : u∈S := hS.symm ▸ hu
  exact ⟨(u:UnitAddCircle),hθ,huS.2,u,huS.1.1,rfl⟩

/-- The actual third strips have exponential widths and cross inside
every second component on one concrete open positive-measure set. -/
theorem concrete_thirdOverlap_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (V : Set ℝ), M < m ∧ m < n ∧ IsOpen V ∧
        0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := secondHigherCritical b p M m
          thirdOverlap b p M m n ⊆ secondOverlap b p M m ∧
          stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
          ∀ i : InitialArcLabel,
            (thirdHigherCritical b p M m n ∩ (J ∩ initialArc (initialBandRadius b) τ i)).Nonempty := by
  obtain ⟨B,hB,h⟩ := concrete_thirdStrips_width σ hσ M L K₁ K₂ hM hspace hK₁ hK₂
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,V,hm,hn,_,hVo,hV,hsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,n,V,hm,hn,hVo,hV,hsub,?_⟩
  intro τ hτ
  obtain ⟨hc,hF,hB⟩ := hgeo τ hτ
  have hwin : τ∈initialTwistWindow := Ioo_subset_Icc_self (hsub hτ)
  have hL : 7*(M+2) ≤ L := by omega
  exact ⟨hc.nested,hF,hB,
    fun i => thirdHigherCritical_meets_second_component b α τ hb' hwin hM hm hn hL i hc⟩

#print axioms thirdStrip_splitFibers_mem_on_closure
#print axioms thirdHigherCritical_meets_second_component
#print axioms concrete_thirdOverlap_geometry

end
end AutonomousStrange.BaseProjective
