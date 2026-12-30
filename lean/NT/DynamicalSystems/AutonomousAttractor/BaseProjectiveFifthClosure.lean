import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthOverlapIntervals

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

theorem fourthHigherClosure_lift_cover (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    closure (fourthHigherCritical b p M m n q) ⊆
      ⋃ i : InitialArcLabel, ((↑) : ℝ→UnitAddCircle) '' closure (fourthHigherArcLift b p M m n q i) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  apply closure_subset_projected_lift_closures
  · intro i
    obtain ⟨l,uR,_,_,hlr,_,he,_,_⟩ := fourthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hL hH hQ i hc
    change IsCompact (closure (fourthHigherArcLift b p M m n q i))
    rw [he,closure_Ioo hlr.ne]
    exact isCompact_Icc
  · intro θ hθ
    have hV := fourthHigherCritical_subset_third b p M m n q hθ
    have hK := thirdHigherCritical_subset_second b p M m n hV
    have hJ := secondHigherCritical_subset_first b p M m hK
    have hI := firstHigherCritical_subset_initial b p M hJ
    rw [firstCritical_four_arcs b τ hb hτ] at hI
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hI
    exact mem_iUnion.mpr ⟨i,u,show u∈fourthHigherArcLift b p M m n q i from ⟨⟨⟨⟨hu,hJ⟩,hK⟩,hV⟩,hθ⟩,rfl⟩

/-- Even if the fourth seed phase is allowed to reach its boundary,
the fifth raw projection gains no points. -/
theorem fifthOverlap_closed_parent_projection (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    Prod.fst '' criticalOverlap b p (closure (fourthHigherCritical b p M m n q)) r ⊆
      Prod.fst '' fifthOverlap b p M m n q r := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := fourthHigherCritical b p M m n q
  intro hc θ hθ
  have hJ : θ∈closure J := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p (closure J) r hz
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp
    (fourthHigherClosure_lift_cover b α τ hb hτ hM hm hn hq hL hH hQ hc.earlier hJ)
  obtain ⟨x,hx,y,hy,hg⟩ := overlap_graph_zero_of_projection b α τ a (closure J) (by omega) hθ
  let S := fourthHigherArcLift b p M m n q i
  obtain ⟨l,uR,_,_,hlr,_,hS,hlz,hrz⟩ := fourthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hL hH hQ i hc.earlier
  change S=Ioo l uR at hS
  have hclosure : closure S=Icc l uR := by rw [hS,closure_Ioo hlr.ne]
  have hu' : u∈Icc l uR := hclosure ▸ hu
  have hstrict := fifthStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hn hq hr i hx hy hc hu
  rw [hg] at hstrict
  have hul : l≠u := by
    intro he
    subst u
    by_cases hi : i.2=true
    · simp only [secondOrientedUpper,if_pos hi] at hlz
      exact hstrict.2.ne' hlz
    · simp only [secondOrientedUpper,if_neg hi,neg_eq_zero] at hlz
      exact hstrict.1.ne hlz
  have hur : u≠uR := by
    intro he
    subst u
    by_cases hi : i.2=true
    · simp only [secondOrientedLower,if_pos hi] at hrz
      exact hstrict.1.ne hrz
    · simp only [secondOrientedLower,if_neg hi,neg_eq_zero] at hrz
      exact hstrict.2.ne' hrz
  have huS : u∈S := hS.symm ▸ (show u∈Ioo l uR from
    ⟨lt_of_le_of_ne hu'.1 hul,lt_of_le_of_ne hu'.2 hur⟩)
  exact (criticalOverlap_projection_iff_graph_zero b α τ a J (by omega) huS.2
    (fun x hx y hy => fifthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq hr i
      hx hy hc (subset_closure huS))).mpr
      ⟨x,hx,y,hy,hg⟩

theorem fifthOverlap_projection_subset_closure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    Prod.fst '' fifthOverlap b p M m n q r ⊆ closure (fifthHigherCritical b p M m n q r) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc θ hθ
  have hJ : θ∈fourthHigherCritical b p M m n q := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p _ r hz
  have hJ₃ := fourthHigherCritical_subset_third b p M m n q hJ
  have hJ₂ := thirdHigherCritical_subset_second b p M m n hJ₃
  have hJ₁ := secondHigherCritical_subset_first b p M m hJ₂
  have hI := firstHigherCritical_subset_initial b p M hJ₁
  rw [firstCritical_four_arcs b τ hb hτ] at hI
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hI
  obtain ⟨l,uR,_,_,hlr,hraw,hopen,_,_⟩ := fifthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hr hL hH hQ hP i hc
  have huR : u∈fifthRawHigherArcLift b p M m n q r i := ⟨⟨⟨⟨⟨hu,hJ₁⟩,hJ₂⟩,hJ₃⟩,hJ⟩,hθ⟩
  have huC : u∈closure (fifthHigherArcLift b p M m n q r i) := by
    rw [hopen,closure_Ioo hlr.ne,← hraw]
    exact huR
  exact closure_minimal (s := fifthHigherArcLift b p M m n q r i)
    (show fifthHigherArcLift b p M m n q r i ⊆
        ((↑) : ℝ→UnitAddCircle) ⁻¹' closure (fifthHigherCritical b p M m n q r)
      from fun _ hs => subset_closure hs.2)
    (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) huC

/-- At or on the boundary of the fourth region, an excursion that
misses the closed fifth region cannot have both good seed bands. -/
theorem fourthHigherClosure_excursion_obstruction (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r L H Q P : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) (hP : 120*(q+2) ≤ P+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FifthOverlapOrbitControl b p M m n q r L H Q P →
    ∀ z : Torus, z.1∈closure (fourthHigherCritical b p M m n q) →
      z.1∉closure (fifthHigherCritical b p M m n q r) →
      ¬ ((((baseReturn p).symm^[r-1]) z).2∈firstContracting b ∧
         (((baseReturn p)^[r+1]) z).2∈firstExpanding b) := by
  dsimp only
  intro hc
  exact critical_excursion_obstruction b _ _ _ r
    ((fifthOverlap_closed_parent_projection b α τ hb hτ hM hm hn hq hr (by omega) hH hQ hc).trans
      (fifthOverlap_projection_subset_closure b α τ hb hτ hM hm hn hq hr hL hH hQ hP hc))

/-- All four literal fifth intervals and their two extreme-root
equations hold on a single concrete positive-measure cell. -/
theorem concrete_fifthHigher_intervals (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ K₄ : ℕ) (hM : 0 < M) (hL : 120*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let e := fifthMixedCellRadius b M m n L
        let V := Ioo (v-2*e) (v+2*e)
        M < m ∧ m < n ∧ n < q ∧ q < r ∧
        IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let a := scaleAnisotropy b (by linarith)
          let p : Parameter := (α,a,τ)
          ∀ i : InitialArcLabel,
            let S := fourthHigherArcLift b p M m n q i
            ∃ l uR, l∈S ∧ uR∈S ∧ l < uR ∧
              fifthRawHigherArcLift b p M m n q r i=Icc l uR ∧
              fifthHigherArcLift b p M m n q r i=Ioo l uR ∧
              secondOrientedUpper b α a τ r i l=0 ∧ secondOrientedLower b α a τ r i uR=0 := by
  obtain ⟨B,hB,h⟩ := concrete_fifthOverlap_orbit_control σ hσ M L K₁ K₂ K₃ K₄
    hM (by omega) hK₁ hK₂ hK₃ hK₄
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,_,_,hH,hQ,hP,hVo,hVμ,hsub,hc⟩ := h b hb α hα
  refine ⟨hb',m,n,q,r,v,hm,hn,hq,hr,hVo,hVμ,hsub,?_⟩
  intro τ hτ
  dsimp only
  intro i
  exact fifthHigherArcLift_geometry b α τ hb' (Ioo_subset_Icc_self (hsub hτ))
    hM hm hn hq hr hL hH hQ hP i (hc τ hτ)

#print axioms concrete_fifthHigher_intervals
#print axioms fourthHigherClosure_lift_cover
#print axioms fifthOverlap_closed_parent_projection
#print axioms fifthOverlap_projection_subset_closure
#print axioms fourthHigherClosure_excursion_obstruction

end
end AutonomousStrange.BaseProjective
