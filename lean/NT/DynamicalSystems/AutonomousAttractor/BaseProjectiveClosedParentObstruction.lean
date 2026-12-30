import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveHigherExcursionObstruction
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdMixedSeparation

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- A positive pointwise return gap gives a no-return statement for
the closure as well. No closed points can return exactly. -/
theorem noShortReturn_closure_of_separation (J : Set UnitAddCircle) (ω : UnitAddCircle)
    (R : ℝ) (hR : 0 < R) (L : ℕ)
    (h : ∀ n : ℕ, 0 < n → n ≤ L → ∀ x∈J, ∀ y∈J, R < dist y (x+(n:ℤ) • ω)) :
    ∀ n : ℕ, 0 < n → n ≤ L → ∀ x∈closure J, ∀ y∈closure J, y≠x+(n:ℤ) • ω := by
  intro n hn hnL x hx y hy he
  let v := (n:ℤ) • ω
  have h₁ (a : UnitAddCircle) (ha : a∈J) : R ≤ dist y (a+v) :=
    closure_minimal (fun r hr => (h n hn hnL a ha r hr).le)
      (isClosed_le continuous_const (continuous_id.dist continuous_const)) hy
  have h₂ : R ≤ dist y (x+v) :=
    closure_minimal h₁
      (isClosed_le continuous_const (continuous_const.dist (continuous_id.add continuous_const))) hx
  change y=x+v at he
  rw [← he,dist_self] at h₂
  exact hR.not_ge h₂

/-- A positive mixed gap also separates the closure of the higher
region from the old translated region. -/
theorem mixedSeedGap.closure_left {A B : Set UnitAddCircle} {ω : UnitAddCircle}
    {h : ℕ} {m : ℤ} {ε : ℝ} (hε : 0 < ε) (hg : mixedSeedGap A B ω h m ε) :
    mixedSeedGap (closure A) B ω h m (ε/2) := by
  intro k hk x hx y hy
  let Y := y+k • ω
  let v := (m+1) • ω
  let w := (1-m) • ω
  have hv : ε ≤ dist Y (x+v) :=
    closure_minimal (fun a ha => (hg k hk a ha y hy).1.le)
      (isClosed_le continuous_const (continuous_const.dist (continuous_id.add continuous_const))) hx
  have hw : ε ≤ dist Y (x+w) :=
    closure_minimal (fun a ha => (hg k hk a ha y hy).2.le)
      (isClosed_le continuous_const (continuous_const.dist (continuous_id.add continuous_const))) hx
  have hlt : ε/2 < ε := by linarith
  exact ⟨hlt.trans_le hv,hlt.trans_le hw⟩

theorem mixedSeedGap.closure_right {A B : Set UnitAddCircle} {ω : UnitAddCircle}
    {h : ℕ} {m : ℤ} {ε : ℝ} (hε : 0 < ε) (hg : mixedSeedGap A B ω h m ε) :
    mixedSeedGap A (closure B) ω h m (ε/2) := by
  intro k hk x hx y hy
  let Z := fun s : UnitAddCircle => s+k • ω
  let v := x+(m+1) • ω
  let w := x+(1-m) • ω
  have hZ : Continuous Z := continuous_id.add continuous_const
  have hv : ε ≤ dist (Z y) v :=
    closure_minimal (fun a ha => (hg k hk x hx a ha).1.le)
      (isClosed_le continuous_const (hZ.dist continuous_const)) hy
  have hw : ε ≤ dist (Z y) w :=
    closure_minimal (fun a ha => (hg k hk x hx a ha).2.le)
      (isClosed_le continuous_const (hZ.dist continuous_const)) hy
  have hlt : ε/2 < ε := by linarith
  exact ⟨hlt.trans_le hv,hlt.trans_le hw⟩

/-- Each closed point of the first higher region belongs to the
projection of one of the four closed real interval lifts. -/
theorem firstHigherClosure_lift_cover (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    closure (firstHigherCritical b p M) ⊆
      ⋃ i : InitialArcLabel, ((↑) : ℝ→UnitAddCircle) '' closure (firstHigherArcLift b p M i) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let A (i : InitialArcLabel) :=
    ((↑) : ℝ→UnitAddCircle) '' closure (firstHigherArcLift b p M i)
  have hclosed (i : InitialArcLabel) : IsClosed (A i) := by
    obtain ⟨he,hlr⟩ := firstHigherArcLift_eq_Ioo b α τ hb hτ hM hNR i
    change IsClosed (((↑) : ℝ→UnitAddCircle) '' closure (firstHigherArcLift b p M i))
    rw [he,closure_Ioo hlr.ne]
    exact (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed
  apply closure_minimal _ (isClosed_iUnion_of_finite hclosed)
  intro θ hθ
  have hc := firstHigherCritical_subset_initial b p M hθ
  rw [firstCritical_four_arcs b τ hb hτ] at hc
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hc
  exact mem_iUnion.mpr ⟨i,u,subset_closure (show u∈firstHigherArcLift b p M i from ⟨hu,hθ⟩),rfl⟩

theorem firstHigherClosure_subset_initial (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M : ℕ} (hM : 0 < M)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) M) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    closure (firstHigherCritical b p M) ⊆ firstCritical b τ := by
  dsimp only
  intro θ hθ
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp (firstHigherClosure_lift_cover b α τ hb hτ hM hNR hθ)
  rw [firstCritical_four_arcs b τ hb hτ]
  exact mem_iUnion.mpr ⟨i,u,firstHigherArcLift_closure_subset b α τ hb hτ hM hNR i hu,rfl⟩

/-- Independently of the chosen base region, an actual point of
a raw overlap gives a zero of a pair of its strip graphs. -/
theorem overlap_graph_zero_of_projection (b α τ : ℝ) (a : Pos)
    (J : Set UnitAddCircle) {m : ℕ} (hm : 0 < m) {u : ℝ}
    (hu : (u:UnitAddCircle)∈Prod.fst '' criticalOverlap b (α,a,τ) J m) :
    ∃ x∈firstContracting b, ∃ y∈firstExpanding b,
      firstStripGraphDifference α a id (fun _ => τ) x y m u=0 := by
  let p : Parameter := (α,a,τ)
  let F := baseReturn p
  let θ := (u:UnitAddCircle)
  obtain ⟨z,⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩,hθ⟩ := hu
  have hxp := (congrArg Prod.fst hxz).trans hθ
  rw [baseReturn_first_iterate] at hxp
  have hyp := (congrArg Prod.fst hyz).trans hθ
  rw [baseReturn_symm_first_iterate] at hyp
  change y.1-(m+1) • (α:UnitAddCircle)=θ at hyp
  have hxf : x=forwardPhaseSeed p m θ x.2 :=
    Prod.ext (eq_sub_of_add_eq hxp) rfl
  have hyf : y=backwardPhaseSeed p m θ y.2 :=
    Prod.ext (eq_add_of_sub_eq hyp) rfl
  have hwF : (F^[m]) x=F z := by
    have he := iterate_succ_apply' (F : Torus→Torus) (m-1) x
    rw [show (m-1).succ=m by omega,hxz] at he
    exact he
  have hwB : (F.symm^[m]) y=F z := by
    have he : F.symm ((F.symm^[m]) y)=z := by
      rw [← iterate_succ_apply' (F.symm : Torus→Torus) m y]
      exact hyz
    exact (F.apply_symm_apply _).symm.trans (congrArg F he)
  refine ⟨x.2,hx.2,y.2,hy.2,sub_eq_zero.mpr ?_⟩
  rw [forwardStripCurve_eq_iterate,backwardStripCurve_eq_iterate,← hxf,← hyf,hwF,hwB]

/-- Closing the parent base region adds no projected second overlap.
At a parent endpoint no two long strips can meet because the strict
short bracketing keeps every long graph difference away from zero. -/
theorem secondOverlap_closed_parent_projection (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    Prod.fst '' criticalOverlap b p (closure (firstHigherCritical b p M)) m ⊆
      Prod.fst '' secondOverlap b p M m := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let J := firstHigherCritical b p M
  intro hc θ hθ
  have hJ : θ∈closure J := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p (closure J) m hz
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp (firstHigherClosure_lift_cover b α τ hb hτ hM hc.initial hJ)
  obtain ⟨x,hx,y,hy,hg⟩ := overlap_graph_zero_of_projection b α τ a (closure J)
    (by omega : 0 < m) hθ
  let S := firstHigherArcLift b p M i
  let l := sInf S
  let r := sSup S
  obtain ⟨hS,hlr⟩ := firstHigherArcLift_eq_Ioo b α τ hb hτ hM hc.initial i
  change S=Ioo l r at hS
  have hclosure : closure S=Icc l r := by rw [hS,closure_Ioo (ne_of_lt hlr)]
  have hu' : u∈Icc l r := hclosure ▸ hu
  have hstrict := secondStrip_diff_strictly_inside_short_extremes b α τ hb hτ hM hm
    (by omega : 2*M+1 ≤ L) i hx hy hc hu
  rw [hg] at hstrict
  have hEnds := (firstHigherArcLift_endpoints_extreme_roots b α τ hb hτ hM hc.initial i).2
  have hul : l≠u := by
    intro he
    subst u
    by_cases h : i.2=true
    · rw [if_pos h] at hEnds
      exact hstrict.2.ne' hEnds.1
    · rw [if_neg h] at hEnds
      exact hstrict.1.ne hEnds.1
  have hur : u≠r := by
    intro he
    subst u
    by_cases h : i.2=true
    · rw [if_pos h] at hEnds
      exact hstrict.1.ne hEnds.2
    · rw [if_neg h] at hEnds
      exact hstrict.2.ne' hEnds.2
  have huS : u∈S := hS.symm ▸ (show u∈Ioo l r from
    ⟨lt_of_le_of_ne hu'.1 hul,lt_of_le_of_ne hu'.2 hur⟩)
  exact (secondOverlap_projection_iff_graph_zero b α τ hb hτ hM hm i hc huS).mpr
    ⟨x,hx,y,hy,hg⟩

/-- Even at a boundary visit of I₁, outside closure(I₂), the two
trapping-band memberships at the earlier and later times cannot
both hold. -/
theorem firstHigherClosure_excursion_obstruction (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    ∀ z : Torus, z.1∈closure (firstHigherCritical b p M) →
      z.1∉closure (secondHigherCritical b p M m) →
      ¬ ((((baseReturn p).symm^[m-1]) z).2∈firstContracting b ∧
         (((baseReturn p)^[m+1]) z).2∈firstExpanding b) := by
  dsimp only
  intro hc
  exact critical_excursion_obstruction b _ _ _ m
    ((secondOverlap_closed_parent_projection b α τ hb hτ hM hm hL hc).trans
      (secondOverlap_projection_subset_closure b α τ hb hτ hM hm hL hc))

#print axioms noShortReturn_closure_of_separation
#print axioms mixedSeedGap.closure_left
#print axioms mixedSeedGap.closure_right
#print axioms firstHigherClosure_subset_initial
#print axioms secondOverlap_closed_parent_projection
#print axioms firstHigherClosure_excursion_obstruction

end
end AutonomousStrange.BaseProjective
