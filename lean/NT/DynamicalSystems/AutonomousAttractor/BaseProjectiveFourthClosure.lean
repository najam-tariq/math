import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthOverlapIntervals

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

theorem thirdHigherClosure_lift_cover (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H →
    closure (thirdHigherCritical b p M m n) ⊆
      ⋃ i : InitialArcLabel, ((↑) : ℝ→UnitAddCircle) '' closure (thirdHigherArcLift b p M m n i) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  apply closure_subset_projected_lift_closures
  · intro i
    obtain ⟨l,r,_,_,hlr,_,he,_,_⟩ := thirdHigherArcLift_geometry b α τ hb hτ hM hm hn hL hH i hc
    change IsCompact (closure (thirdHigherArcLift b p M m n i))
    rw [he,closure_Ioo hlr.ne]
    exact isCompact_Icc
  · intro θ hθ
    have hK := thirdHigherCritical_subset_second b p M m n hθ
    have hJ := secondHigherCritical_subset_first b p M m hK
    have hI := firstHigherCritical_subset_initial b p M hJ
    rw [firstCritical_four_arcs b τ hb hτ] at hI
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hI
    exact mem_iUnion.mpr ⟨i,u,show u∈thirdHigherArcLift b p M m n i from ⟨⟨⟨hu,hJ⟩,hK⟩,hθ⟩,rfl⟩

/-- Even if the third seed phase is allowed to reach its boundary,
the fourth raw projection gains no points. -/
theorem fourthOverlap_closed_parent_projection (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    Prod.fst '' criticalOverlap b p (closure (thirdHigherCritical b p M m n)) q ⊆
      Prod.fst '' fourthOverlap b p M m n q := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := thirdHigherCritical b p M m n
  intro hc θ hθ
  have hJ : θ∈closure J := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p (closure J) q hz
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp
    (thirdHigherClosure_lift_cover b α τ hb hτ hM hm hn hL hH hc.earlier hJ)
  obtain ⟨x,hx,y,hy,hg⟩ := overlap_graph_zero_of_projection b α τ a (closure J) (by omega) hθ
  let S := thirdHigherArcLift b p M m n i
  obtain ⟨l,r,_,_,hlr,_,hS,hlz,hrz⟩ := thirdHigherArcLift_geometry b α τ hb hτ hM hm hn hL hH i hc.earlier
  change S=Ioo l r at hS
  have hclosure : closure S=Icc l r := by rw [hS,closure_Ioo hlr.ne]
  have hu' : u∈Icc l r := hclosure ▸ hu
  have hstrict := fourthStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hn hq i hx hy hc hu
  rw [hg] at hstrict
  have hul : l≠u := by
    intro he
    subst u
    by_cases hi : i.2=true
    · simp only [secondOrientedUpper,if_pos hi] at hlz
      exact hstrict.2.ne' hlz
    · simp only [secondOrientedUpper,if_neg hi,neg_eq_zero] at hlz
      exact hstrict.1.ne hlz
  have hur : u≠r := by
    intro he
    subst u
    by_cases hi : i.2=true
    · simp only [secondOrientedLower,if_pos hi] at hrz
      exact hstrict.1.ne hrz
    · simp only [secondOrientedLower,if_neg hi,neg_eq_zero] at hrz
      exact hstrict.2.ne' hrz
  have huS : u∈S := hS.symm ▸ (show u∈Ioo l r from
    ⟨lt_of_le_of_ne hu'.1 hul,lt_of_le_of_ne hu'.2 hur⟩)
  exact (criticalOverlap_projection_iff_graph_zero b α τ a J (by omega) huS.2
    (fun x hx y hy => fourthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq i
      hx hy hc (subset_closure huS))).mpr
      ⟨x,hx,y,hy,hg⟩

theorem fourthOverlap_projection_subset_closure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    Prod.fst '' fourthOverlap b p M m n q ⊆ closure (fourthHigherCritical b p M m n q) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc θ hθ
  have hJ : θ∈thirdHigherCritical b p M m n := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p _ q hz
  have hJ₂ := thirdHigherCritical_subset_second b p M m n hJ
  have hJ₁ := secondHigherCritical_subset_first b p M m hJ₂
  have hI := firstHigherCritical_subset_initial b p M hJ₁
  rw [firstCritical_four_arcs b τ hb hτ] at hI
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hI
  obtain ⟨l,r,_,_,hlr,hraw,hopen,_,_⟩ := fourthHigherArcLift_geometry b α τ hb hτ hM hm hn hq hL hH hQ i hc
  have huR : u∈fourthRawHigherArcLift b p M m n q i := ⟨⟨⟨⟨hu,hJ₁⟩,hJ₂⟩,hJ⟩,hθ⟩
  have huC : u∈closure (fourthHigherArcLift b p M m n q i) := by
    rw [hopen,closure_Ioo hlr.ne,← hraw]
    exact huR
  exact closure_minimal (s := fourthHigherArcLift b p M m n q i)
    (show fourthHigherArcLift b p M m n q i ⊆
        ((↑) : ℝ→UnitAddCircle) ⁻¹' closure (fourthHigherCritical b p M m n q)
      from fun _ hs => subset_closure hs.2)
    (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) huC

/-- At or on the boundary of the third region, an excursion that
misses the closed fourth region cannot have both good seed bands. -/
theorem thirdHigherClosure_excursion_obstruction (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L H Q →
    ∀ z : Torus, z.1∈closure (thirdHigherCritical b p M m n) →
      z.1∉closure (fourthHigherCritical b p M m n q) →
      ¬ ((((baseReturn p).symm^[q-1]) z).2∈firstContracting b ∧
         (((baseReturn p)^[q+1]) z).2∈firstExpanding b) := by
  dsimp only
  intro hc
  exact critical_excursion_obstruction b _ _ _ q
    ((fourthOverlap_closed_parent_projection b α τ hb hτ hM hm hn hq hL (by omega) hc).trans
      (fourthOverlap_projection_subset_closure b α τ hb hτ hM hm hn hq hL hH hQ hc))

#print axioms thirdHigherClosure_lift_cover
#print axioms fourthOverlap_closed_parent_projection
#print axioms fourthOverlap_projection_subset_closure
#print axioms thirdHigherClosure_excursion_obstruction

end
end AutonomousStrange.BaseProjective
