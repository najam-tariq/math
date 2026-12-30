import NT.MetricGeometry.SparseBranches.InverseLimitSections

open Set Filter
open scoped Topology
namespace SparseBranching
noncomputable section

/-- Split a finite arclength route at any prescribed time. -/
theorem Route.split {n : ℕ} {p q : RawPoint n} {a : ℝ} (h : Route n p q a) :
    ∀ t, 0≤t → t≤a → ∃ z, Route n p z t ∧ Route n z q (a-t) := by
  induction h with
  | along x y s =>
    intro t ht hta
    by_cases hxy : x.val≤y.val
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hta ⊢
      let z : RealPosition := ⟨x.val+t,by
        exact ⟨by linarith [x.property.1],by linarith [y.property.2]⟩⟩
      refine ⟨(z,s),?_,?_⟩
      · have he : |x.val-z.val|=t := by
          rw [abs_of_nonpos (by change x.val-(x.val+t)≤0; linarith)]
          change -(x.val-(x.val+t))=t
          ring
        exact he ▸ Route.along x z s
      · have he : |z.val-y.val|= -(x.val-y.val)-t := by
          rw [abs_of_nonpos (by change x.val+t-y.val≤0; linarith)]
          change -(x.val+t-y.val)=_
          ring
        exact he ▸ Route.along z y s
    · have hxy' : y.val≤x.val := le_of_not_ge hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hxy')] at hta ⊢
      let z : RealPosition := ⟨x.val-t,by
        exact ⟨by linarith [y.property.1],by linarith [x.property.2]⟩⟩
      refine ⟨(z,s),?_,?_⟩
      · have he : |x.val-z.val|=t := by
          rw [abs_of_nonneg (by change x.val-(x.val-t)≥0; linarith)]
          change x.val-(x.val-t)=t
          ring
        exact he ▸ Route.along x z s
      · have he : |z.val-y.val|=x.val-y.val-t := by
          rw [abs_of_nonneg (by change x.val-t-y.val≥0; linarith)]
          change x.val-t-y.val=_
          ring
        exact he ▸ Route.along z y s
  | switch x s u hs =>
    intro t ht hta
    have hzero : t=0 := le_antisymm hta ht
    subst t
    simpa only [sub_zero] using ⟨(x,s),Route.refl (x,s),Route.switch x s u hs⟩
  | @join p q r a b h g ih ig =>
    intro t ht hta
    by_cases hle : t≤a
    · obtain ⟨z,hz,hz'⟩ := ih t ht hle
      have he : (a-t)+b=a+b-t := by ring
      exact ⟨z,hz,he ▸ Route.join hz' g⟩
    · obtain ⟨z,hz,hz'⟩ := ig (t-a) (by linarith) (by linarith)
      have he : a+(t-a)=t := by ring
      have he' : b-(t-a)=a+b-t := by ring
      exact ⟨z,he ▸ Route.join h hz,he' ▸ hz'⟩

theorem point_approx_midpoint (n : ℕ) (p q : Point n) {ε : ℝ} (hε : 0<ε) :
    ∃ z, dist p z<dist p q/2+ε ∧ dist z q<dist p q/2+ε := by
  have ha : routeDistance (pointRaw p) (pointRaw q)<dist p q+2*ε := by
    change dist p q<dist p q+2*ε
    linarith
  obtain ⟨a,hr,ha⟩ := exists_route_lt ha
  have ha' := hr.nonneg
  obtain ⟨⟨x,s⟩,hl,hu⟩ := hr.split (a/2) (by linarith) (by linarith)
  refine ⟨pointAt x s,?_,?_⟩
  · have h := routeDistance_le (.join hl (normalized_route x s))
    change routeDistance (pointRaw p) (pointRaw (pointAt x s))<_
    linarith only [h,ha]
  · have h := routeDistance_le (.join (normalized_route x s).reverse hu)
    change routeDistance (pointRaw (pointAt x s)) (pointRaw q)<_
    linarith only [h,ha]

/-- In a compact metric space, arbitrary approximate midpoints yield an exact one. -/
theorem exact_midpoint_of_compact {X : Type*} [MetricSpace X] [CompactSpace X] (p q : X)
    (h : ∀ ε>0, ∃ z, dist p z<dist p q/2+ε ∧ dist z q<dist p q/2+ε) :
    ∃ z, dist p z=dist p q/2 ∧ dist z q=dist p q/2 := by
  let f : X → ℝ := fun z => max (dist p z) (dist z q)
  have hc : Continuous f := (continuous_const.dist continuous_id).max
    (continuous_id.dist continuous_const)
  obtain ⟨z,_,hz⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_isMinOn
    ⟨p,mem_univ p⟩ hc.continuousOn
  have hle : f z≤dist p q/2 := by
    by_contra! hh
    obtain ⟨w,hw₁,hw₂⟩ := h (f z-dist p q/2) (by linarith)
    have hlt : f w<f z := max_lt (by linarith only [hw₁]) (by linarith only [hw₂])
    exact (not_lt_of_ge (show f z≤f w from hz (mem_univ w))) hlt
  have hl := (le_max_left (dist p z) (dist z q)).trans hle
  have hu := (le_max_right (dist p z) (dist z q)).trans hle
  have htri := dist_triangle p z q
  exact ⟨z,by linarith only [hl,hu,htri],by linarith only [hl,hu,htri]⟩

theorem point_midpoint (n : ℕ) (p q : Point n) :
    ∃ z, dist p z=dist p q/2 ∧ dist z q=dist p q/2 :=
  exact_midpoint_of_compact p q fun _ hε => point_approx_midpoint n p q hε

/-- The actual metric inverse limit has exact midpoints. -/
theorem towerLimit_midpoint (p q : TowerLimit) :
    ∃ z, dist p z=dist p q/2 ∧ dist z q=dist p q/2 := by
  apply exact_midpoint_of_compact
  intro ε hε
  obtain ⟨n,hn⟩ := (distortionBudget_tendsto_zero.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hw₁,hw₂⟩ := point_midpoint n (project n p) (project n q)
  let z := levelSection n w
  have hz : project n z=w := project_levelSection n w
  have hl := project_dist_error n p z
  have hu := project_dist_error n z q
  rw [hz,hw₁] at hl
  rw [hz,hw₂] at hu
  have hpq := project_dist_le n p q
  exact ⟨z,by linarith only [hl,hn,hpq],by linarith only [hu,hn,hpq]⟩

#print axioms point_midpoint
#print axioms towerLimit_midpoint

end
end SparseBranching
