import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthStripWidths

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The fourth bands at q−n persist on the closed third lift. -/
theorem fourthStrip_splitFibers_mem_on_closure (b : ℝ) (p : Parameter) {M m n q L H Q : ℕ}
    (hb : 1 < b) (hc : FourthOverlapOrbitControl b p M m n q L H Q)
    (i : InitialArcLabel) {u : ℝ} (hu : u∈closure (thirdHigherArcLift b p M m n i))
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    forwardSplitFiber p n q (u:UnitAddCircle) x∈firstContracting b ∧
    backwardSplitFiber p n q (u:UnitAddCircle) y∈firstExpanding b := by
  apply splitFibers_mem_on_closure b p n q hb _ hu x y
  · intro v hv
    exact (hc.leg false _ (forwardPhaseSeed_mem b p _ q hv.2 hx)).1
  · intro v hv
    exact (hc.leg true _ (backwardPhaseSeed_mem b p _ q hv.2 hy)).1

/-- The fourth curves inherit the common small-angle chart from
the shorter third curves, even at closed parent endpoints. -/
theorem fourthCurves_small_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (i : InitialArcLabel) {u : ℝ}
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    FourthOverlapOrbitControl b p M m n q L H Q → u∈closure (thirdHigherArcLift b p M m n i) →
    dist (firstForwardStripCurve α a id (fun _ => τ) x q u) 0 < 1/4 ∧
    dist (firstBackwardStripCurve α a id (fun _ => τ) y q u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < n) hq.le u x y
  obtain ⟨hx',hy'⟩ := fourthStrip_splitFibers_mem_on_closure b p (by linarith) hc i hu hx hy
  rw [hF,hB]
  exact thirdCurves_small_on_parentClosure b α τ hb hτ hM hm hn i hc.earlier
    (closure_mono inter_subset_left hu) _ hx' _ hy'

/-- The fourth seed curves cross in the interior of every actual
third component, using the two third endpoint equations. -/
theorem fourthHigherCritical_meets_third_component (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    (fourthHigherCritical b p M m n q ∩ (thirdHigherCritical b p M m n ∩
      initialArc (initialBandRadius b) τ i)).Nonempty := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := thirdHigherArcLift b p M m n i
  let J := thirdHigherCritical b p M m n
  let Lo := firstStripLowerDiff b α a id (fun _ => τ) n
  let Hi := firstStripUpperDiff b α a id (fun _ => τ) n
  intro hc
  obtain ⟨l,r,_,_,hlr,_,hS,hlz,hrz⟩ := thirdHigherArcLift_geometry b α τ hb hτ
    hM hm hn hL hH i hc.earlier
  change S=Ioo l r at hS
  have hSc : closure S=Icc l r := by rw [hS,closure_Ioo hlr.ne]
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
      Lo u ≤ firstStripGraphDifference α a id (fun _ => τ) x 0 q u ∧
        firstStripGraphDifference α a id (fun _ => τ) x 0 q u ≤ Hi u := by
    have huC : u∈closure S := hSc.symm ▸ hu
    obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < n) hq.le u x 0
    obtain ⟨hx',hy'⟩ := fourthStrip_splitFibers_mem_on_closure b p hb₁ hc i huC hx hy
    unfold firstStripGraphDifference
    rw [hF,hB]
    exact strip_difference_between_extremes b α τ a hb₁
      (thirdCurves_small_on_parentClosure b α τ hb hτ hM hm hn i hc.earlier
        (closure_mono inter_subset_left huC)) hx' hy'
  have hsmall (u : ℝ) (hu : u∈Icc l r) {x : UnitAddCircle} (hx : x∈firstContracting b) :
      dist (firstForwardStripCurve α a id (fun _ => τ) x q u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) 0 q u) 0 < 1/4 := by
    have huC : u∈closure S := hSc.symm ▸ hu
    exact fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i hx hy hc huC
  obtain ⟨u,hu,hθ⟩ := criticalStrip_center_crossing b α τ a hb₁ q (by omega)
    J isOpen_interior l r hlr i Lo Hi hsign (fun u hu => (show u∈S from hS.symm ▸ hu).2) hbracket hsmall
  have huS : u∈S := hS.symm ▸ hu
  exact ⟨(u:UnitAddCircle),hθ,huS.2,u,huS.1.1.1,rfl⟩

/-- The torus nesting, fourth widths and four interior crossings
hold together on the fixed fourth-time positive-measure cell. -/
theorem concrete_fourthOverlap_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let V := Ioo (s-2*e) (s+2*e)
        M < m ∧ m < n ∧ n < q ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := thirdHigherCritical b p M m n
          fourthOverlap b p M m n q ⊆ thirdOverlap b p M m n ∧
          stripFiberWidthLE (criticalForwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J q) ((b⁻¹)^(q/2)/2) ∧
          ∀ i : InitialArcLabel,
            (fourthHigherCritical b p M m n q ∩ (J ∩ initialArc (initialBandRadius b) τ i)).Nonempty := by
  obtain ⟨B,hB,h⟩ := concrete_fourthStrips_width σ hσ M L K₁ K₂ K₃ hM hL hK₁ hK₂ hK₃
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,s,hm,hn,hq,hH,_,hVo,hVμ,hVsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,n,q,s,hm,hn,hq,hVo,hVμ,hVsub,?_⟩
  intro τ hτ
  obtain ⟨hc,hF,hB⟩ := hgeo τ hτ
  exact ⟨hc.nested,hF,hB,fun i =>
    fourthHigherCritical_meets_third_component b α τ hb' (Ioo_subset_Icc_self (hVsub hτ))
      hM hm hn hq hL (by omega) i hc⟩

#print axioms fourthStrip_splitFibers_mem_on_closure
#print axioms fourthCurves_small_on_parentClosure
#print axioms fourthHigherCritical_meets_third_component
#print axioms concrete_fourthOverlap_geometry

end
end AutonomousStrange.BaseProjective
