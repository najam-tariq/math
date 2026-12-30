import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthStripWidths

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The fifth bands at r−q persist on the closed fourth lift. -/
theorem fifthStrip_splitFibers_mem_on_closure (b : ℝ) (p : Parameter) {M m n q r L H Q P : ℕ}
    (hb : 1 < b) (hc : FifthOverlapOrbitControl b p M m n q r L H Q P)
    (i : InitialArcLabel) {u : ℝ} (hu : u∈closure (fourthHigherArcLift b p M m n q i))
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    forwardSplitFiber p q r (u:UnitAddCircle) x∈firstContracting b ∧
    backwardSplitFiber p q r (u:UnitAddCircle) y∈firstExpanding b := by
  apply splitFibers_mem_on_closure b p q r hb _ hu x y
  · intro v hv
    exact (hc.leg false _ (forwardPhaseSeed_mem b p _ r hv.2 hx)).splitGood
  · intro v hv
    exact (hc.leg true _ (backwardPhaseSeed_mem b p _ r hv.2 hy)).splitGood

/-- The fifth curves inherit the common small-angle chart from
the shorter fourth curves, even at closed parent endpoints. -/
theorem fifthCurves_small_on_parentClosure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r) (i : InitialArcLabel) {u : ℝ}
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstExpanding b) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P → u∈closure (fourthHigherArcLift b p M m n q i) →
    dist (firstForwardStripCurve α a id (fun _ => τ) x r u) 0 < 1/4 ∧
    dist (firstBackwardStripCurve α a id (fun _ => τ) y r u) 0 < 1/4 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  intro hc hu
  obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < q) hr.le u x y
  obtain ⟨hx',hy'⟩ := fifthStrip_splitFibers_mem_on_closure b p (by linarith) hc i hu hx hy
  rw [hF,hB]
  exact fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i
    hx' hy' hc.earlier (closure_mono inter_subset_left hu)

/-- The fifth seed curves cross in the interior of every actual
fourth component, using the two fourth endpoint equations. -/
theorem fifthHigherCritical_meets_fourth_component (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (i : InitialArcLabel) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    (fifthHigherCritical b p M m n q r ∩ (fourthHigherCritical b p M m n q ∩
      initialArc (initialBandRadius b) τ i)).Nonempty := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := fourthHigherArcLift b p M m n q i
  let J := fourthHigherCritical b p M m n q
  let Lo := firstStripLowerDiff b α a id (fun _ => τ) q
  let Hi := firstStripUpperDiff b α a id (fun _ => τ) q
  intro hc
  obtain ⟨l,uR,_,_,hlr,_,hS,hlz,hrz⟩ := fourthHigherArcLift_geometry b α τ hb hτ
    hM hm hn hq hL hH hQ i hc.earlier
  change S=Ioo l uR at hS
  have hSc : closure S=Icc l uR := by rw [hS,closure_Ioo hlr.ne]
  have hsign : if i.2=true then Hi l=0 ∧ Lo uR=0 else Lo l=0 ∧ Hi uR=0 := by
    by_cases hi : i.2=true
    · rw [if_pos hi]
      exact ⟨by simpa only [secondOrientedUpper,if_pos hi,Hi] using hlz,
        by simpa only [secondOrientedLower,if_pos hi,Lo] using hrz⟩
    · rw [if_neg hi]
      exact ⟨by simpa only [secondOrientedUpper,if_neg hi,neg_eq_zero,Lo] using hlz,
        by simpa only [secondOrientedLower,if_neg hi,neg_eq_zero,Hi] using hrz⟩
  have hy : (0:UnitAddCircle)∈firstExpanding b :=
    interior_subset (firstExpanding_zero_interior b hb₀)
  have hbracket (u : ℝ) (hu : u∈Icc l uR) {x : UnitAddCircle} (hx : x∈firstContracting b) :
      Lo u ≤ firstStripGraphDifference α a id (fun _ => τ) x 0 r u ∧
        firstStripGraphDifference α a id (fun _ => τ) x 0 r u ≤ Hi u := by
    have huC : u∈closure S := hSc.symm ▸ hu
    obtain ⟨hF,hB⟩ := secondStripCurves_factor α a τ (by omega : 0 < q) hr.le u x 0
    obtain ⟨hx',hy'⟩ := fifthStrip_splitFibers_mem_on_closure b p hb₁ hc i huC hx hy
    unfold firstStripGraphDifference
    rw [hF,hB]
    exact strip_difference_between_extremes b α τ a hb₁
      (fun x hx y hy => fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i
        hx hy hc.earlier (closure_mono inter_subset_left huC)) hx' hy'
  have hsmall (u : ℝ) (hu : u∈Icc l uR) {x : UnitAddCircle} (hx : x∈firstContracting b) :
      dist (firstForwardStripCurve α a id (fun _ => τ) x r u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) 0 r u) 0 < 1/4 := by
    have huC : u∈closure S := hSc.symm ▸ hu
    exact fifthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq hr i hx hy hc huC
  obtain ⟨u,hu,hθ⟩ := criticalStrip_center_crossing b α τ a hb₁ r (by omega)
    J isOpen_interior l uR hlr i Lo Hi hsign (fun u hu => (show u∈S from hS.symm ▸ hu).2) hbracket hsmall
  have huS : u∈S := hS.symm ▸ hu
  exact ⟨(u:UnitAddCircle),hθ,huS.2,u,huS.1.1.1.1,rfl⟩

/-- The fifth torus nesting, fiber widths and all four interior
crossings hold together on the fixed fifth-time parameter cell. -/
theorem concrete_fifthOverlap_geometry (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ K₄ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let e := fifthMixedCellRadius b M m n L
        let V := Ioo (v-2*e) (v+2*e)
        M < m ∧ m < n ∧ n < q ∧ q < r ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := fourthHigherCritical b p M m n q
          fifthOverlap b p M m n q r ⊆ fourthOverlap b p M m n q ∧
          stripFiberWidthLE (criticalForwardStrip b p J r) ((b⁻¹)^(r/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J r) ((b⁻¹)^(r/2)/2) ∧
          ∀ i : InitialArcLabel,
            (fifthHigherCritical b p M m n q r ∩ (J ∩ initialArc (initialBandRadius b) τ i)).Nonempty := by
  obtain ⟨B,hB,h⟩ := concrete_fifthStrips_width σ hσ M L K₁ K₂ K₃ K₄ hM hL hK₁ hK₂ hK₃ hK₄
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,hH,hQ,_,hVo,hVμ,hsub,hgeo⟩ := h b hb α hα
  refine ⟨hb',m,n,q,r,v,hm,hn,hq,hr,hVo,hVμ,hsub,?_⟩
  intro τ hτ
  obtain ⟨hc,hF,hB⟩ := hgeo τ hτ
  exact ⟨hc.nested,hF,hB,fun i =>
    fifthHigherCritical_meets_fourth_component b α τ hb' (Ioo_subset_Icc_self (hsub hτ))
      hM hm hn hq hr hL hH hQ i hc⟩

#print axioms fifthStrip_splitFibers_mem_on_closure
#print axioms fifthCurves_small_on_parentClosure
#print axioms fifthHigherCritical_meets_fourth_component
#print axioms concrete_fifthOverlap_geometry

end
end AutonomousStrange.BaseProjective
