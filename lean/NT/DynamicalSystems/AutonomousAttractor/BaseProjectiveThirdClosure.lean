import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdOverlapIntervals

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- A finite union of compact projected interval closures covers
the closure of the open circular regions these intervals cover. -/
theorem closure_subset_projected_lift_closures {ι : Type*} [Finite ι]
    (J : Set UnitAddCircle) (S : ι→Set ℝ)
    (hcompact : ∀ i, IsCompact (closure (S i)))
    (hcover : J ⊆ ⋃ i, ((↑) : ℝ→UnitAddCircle) '' S i) :
    closure J ⊆ ⋃ i, ((↑) : ℝ→UnitAddCircle) '' closure (S i) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite (fun i =>
    ((hcompact i).image (AddCircle.continuous_mk' (1:ℝ))).isClosed))
  intro θ hθ
  obtain ⟨i,s,hs,he⟩ := mem_iUnion.mp (hcover hθ)
  exact mem_iUnion.mpr ⟨i,s,subset_closure hs,he⟩

theorem secondHigherClosure_lift_cover (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    closure (secondHigherCritical b p M m) ⊆
      ⋃ i : InitialArcLabel, ((↑) : ℝ→UnitAddCircle) '' closure (secondHigherArcLift b p M m i) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc
  apply closure_subset_projected_lift_closures
  · intro i
    obtain ⟨l,r,_,_,hlr,_,he,_,_⟩ := secondHigherArcLift_geometry b α τ hb hτ hM hm hL i hc
    change IsCompact (closure (secondHigherArcLift b p M m i))
    rw [he,closure_Ioo hlr.ne]
    exact isCompact_Icc
  · intro θ hθ
    have hJ := secondHigherCritical_subset_first b p M m hθ
    have hI := firstHigherCritical_subset_initial b p M hJ
    rw [firstCritical_four_arcs b τ hb hτ] at hI
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hI
    exact mem_iUnion.mpr ⟨i,u,show u∈secondHigherArcLift b p M m i from ⟨⟨hu,hJ⟩,hθ⟩,rfl⟩

/-- Even if the second seed phase is allowed to reach its boundary,
the third raw projection gains no points. -/
theorem thirdOverlap_closed_parent_projection (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 7*(M+2) ≤ L) (hH : 2*m+2*M+2 ≤ H) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H →
    Prod.fst '' criticalOverlap b p (closure (secondHigherCritical b p M m)) n ⊆
      Prod.fst '' thirdOverlap b p M m n := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := secondHigherCritical b p M m
  intro hc θ hθ
  have hJ : θ∈closure J := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p (closure J) n hz
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp
    (secondHigherClosure_lift_cover b α τ hb hτ hM hm hL hc.earlier hJ)
  obtain ⟨x,hx,y,hy,hg⟩ := overlap_graph_zero_of_projection b α τ a (closure J) (by omega) hθ
  let S := secondHigherArcLift b p M m i
  obtain ⟨l,r,_,_,hlr,_,hS,hlz,hrz⟩ := secondHigherArcLift_geometry b α τ hb hτ hM hm hL i hc.earlier
  change S=Ioo l r at hS
  have hclosure : closure S=Icc l r := by rw [hS,closure_Ioo hlr.ne]
  have hu' : u∈Icc l r := hclosure ▸ hu
  have hstrict := thirdStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm hn hL hH i hx hy hc hu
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
    (thirdCurves_small_on_parentClosure b α τ hb hτ hM hm hn i hc (subset_closure huS))).mpr
      ⟨x,hx,y,hy,hg⟩

theorem thirdOverlap_projection_subset_closure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H →
    Prod.fst '' thirdOverlap b p M m n ⊆ closure (thirdHigherCritical b p M m n) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc θ hθ
  have hJ : θ∈secondHigherCritical b p M m := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p _ n hz
  have hJ₁ := secondHigherCritical_subset_first b p M m hJ
  have hI := firstHigherCritical_subset_initial b p M hJ₁
  rw [firstCritical_four_arcs b τ hb hτ] at hI
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hI
  obtain ⟨l,r,_,_,hlr,hraw,hopen,_,_⟩ := thirdHigherArcLift_geometry b α τ hb hτ hM hm hn hL hH i hc
  have huR : u∈thirdRawHigherArcLift b p M m n i := ⟨⟨⟨hu,hJ₁⟩,hJ⟩,hθ⟩
  have huC : u∈closure (thirdHigherArcLift b p M m n i) := by
    rw [hopen,closure_Ioo hlr.ne,← hraw]
    exact huR
  exact closure_minimal (s := thirdHigherArcLift b p M m n i)
    (show thirdHigherArcLift b p M m n i ⊆
        ((↑) : ℝ→UnitAddCircle) ⁻¹' closure (thirdHigherCritical b p M m n)
      from fun _ hs => subset_closure hs.2)
    (isClosed_closure.preimage (AddCircle.continuous_mk' (1:ℝ))) huC

/-- At or on the boundary of the second region, an excursion that
misses the closed third region cannot have both good seed bands. -/
theorem secondHigherClosure_excursion_obstruction (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n L H : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    ThirdOverlapOrbitControl b p M m n L H →
    ∀ z : Torus, z.1∈closure (secondHigherCritical b p M m) →
      z.1∉closure (thirdHigherCritical b p M m n) →
      ¬ ((((baseReturn p).symm^[n-1]) z).2∈firstContracting b ∧
         (((baseReturn p)^[n+1]) z).2∈firstExpanding b) := by
  dsimp only
  intro hc
  exact critical_excursion_obstruction b _ _ _ n
    ((thirdOverlap_closed_parent_projection b α τ hb hτ hM hm hn (by omega) (by omega) hc).trans
      (thirdOverlap_projection_subset_closure b α τ hb hτ hM hm hn hL hH hc))

#print axioms closure_subset_projected_lift_closures
#print axioms secondHigherClosure_lift_cover
#print axioms thirdOverlap_closed_parent_projection
#print axioms thirdOverlap_projection_subset_closure
#print axioms secondHigherClosure_excursion_obstruction

end
end AutonomousStrange.BaseProjective
