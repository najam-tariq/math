import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveVerticalBandLimit

namespace AutonomousStrange.BaseProjective

open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

/-- Every forward base orbit of the literal irrational rotation
is dense. A nearby recurrent initial phase can be chosen from the
conull set of points that visit all open sets of positive measure,
and the iterates preserve the initial distance. -/
theorem denseRange_forward_base (p : Parameter) (hα : Irrational p.1) (θ : UnitAddCircle) :
    DenseRange (phaseOrbit p θ) := by
  let F := basePhaseShift p
  let μ : Measure UnitAddCircle := volume
  have hF : Ergodic F μ := basePhaseShift_ergodic p hα
  have hIso : Isometry F := Isometry.of_dist_eq fun x y => dist_add_right x y (p.1:UnitAddCircle)
  have h := ae_frequently_visits_open_sdiff_of_ergodic μ hF
    (fun _ => ∅) (fun _ => MeasurableSet.empty)
  have hVisit : ∀ᵐ x ∂μ, ∀ U : Set UnitAddCircle, IsOpen U → 0<μ U →
      ∃ᶠ n : ℕ in atTop, (F^[n]) x∈U := by
    filter_upwards [h] with x hx U hU hPos
    simpa only [Set.diff_empty] using hx 0 U hU (by rwa [Set.diff_empty])
  have hDense := μ.dense_of_ae hVisit
  intro ψ
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨x,hx,hθx⟩ := Metric.mem_closure_iff.1 (hDense θ) (ε/2) (half_pos hε)
  have hPos : 0<μ (Metric.ball ψ (ε/2)) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (half_pos hε))
  have hIsoN (n : ℕ) : dist ((F^[n]) x) ((F^[n]) θ)=dist x θ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',hIso.dist_eq,ih]
  obtain ⟨k,hk⟩ := (hx _ Metric.isOpen_ball hPos).exists
  refine ⟨phaseOrbit p θ k,⟨k,rfl⟩,?_⟩
  have hIso' : dist ((F^[k]) x) (phaseOrbit p θ k)=dist x θ := by
    rw [←basePhaseShift_iterate p θ k]
    exact hIsoN k
  have hψ : dist ψ ((F^[k]) x)<ε/2 := by
    rw [dist_comm]; exact hk
  have ht := dist_triangle ψ ((F^[k]) x) (phaseOrbit p θ k)
  rw [hIso',dist_comm x θ] at ht
  linarith only [ht,hψ,hθx]

/-- An invariant closed set containing one complete fiber must be
the whole torus. Every forward image of that fiber is complete
over its rotated base phase. -/
theorem closed_invariant_eq_univ_of_full_fiber (p : Parameter) (hα : Irrational p.1)
    {K : Set Torus} (hK : IsClosed K) (hF : MapsTo (baseReturn p) K K) {ζ : UnitAddCircle}
    (hζ : ∀ y : UnitAddCircle, (ζ,y)∈K) : K=univ := by
  have hFiber (k : ℕ) (y : UnitAddCircle) : (phaseOrbit p ζ k,y)∈K := by
    let w := ((baseReturn p).symm^[k]) (phaseOrbit p ζ k,y)
    have hw : w.1=ζ := by
      rw [baseReturn_symm_first_iterate]
      simp only [backPhaseOrbit,phaseOrbit,add_sub_cancel_right]
    have hwK : w∈K := by
      have hh := hζ w.2
      rw [←hw,Prod.mk.eta] at hh
      exact hh
    have h := (hF.iterate k) hwK
    have he : ((baseReturn p)^[k]) w=(phaseOrbit p ζ k,y) :=
      (baseReturn p).right_inv.iterate k _
    rwa [he] at h
  apply eq_univ_of_forall
  rintro ⟨θ,y⟩
  have hSub : range (phaseOrbit p ζ)⊆(fun r : UnitAddCircle => (r,y)) ⁻¹' K := by
    rintro _ ⟨k,rfl⟩
    exact hFiber k y
  have hClosed : IsClosed ((fun r : UnitAddCircle => (r,y)) ⁻¹' K) :=
    hK.preimage (continuous_id.prodMk continuous_const)
  exact closure_minimal hSub hClosed (denseRange_forward_base p hα ζ θ)

/-- If the forward images of the missing fiber arc shrink along
a sequence of times, the orbit closure contains a whole fiber.
The reference endpoint may belong to the retained closed band;
each image of the missing arc is measured from that endpoint. -/
theorem closed_invariant_eq_univ_of_shrinking_complement (p : Parameter)
    (hα : Irrational p.1) {K : Set Torus} (hK : IsClosed K) (hF : MapsTo (baseReturn p) K K)
    (ζ : UnitAddCircle) (E : Set UnitAddCircle) {e : UnitAddCircle} (he : e∈E)
    (hE : ∀ y∈E, (ζ,y)∈K) (time : ℕ→ℕ) (ε : ℕ→ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hPos : ∀ j, 0≤ε j)
    (hGap : ∀ j, ∀ v∉E, dist (((baseReturn p)^[time j]) (ζ,v)).2
      (((baseReturn p)^[time j]) (ζ,e)).2 ≤ ε j) :
    K=univ := by
  let F := baseReturn p
  let center (j : ℕ) := phaseOrbit p ζ (time j)
  have hA (j : ℕ) (y : UnitAddCircle) : ∃ z∈K, dist (center j,y) z≤ε j := by
    let z := (center j,y)
    let u := (F.symm^[time j]) z
    have hu₁ : u.1=ζ := by
      rw [baseReturn_symm_first_iterate]
      simp only [z,center,backPhaseOrbit,phaseOrbit,add_sub_cancel_right]
    have hu : (ζ,u.2)=u := (Prod.ext hu₁.symm rfl)
    have hz : (F^[time j]) u=z := F.right_inv.iterate (time j) _
    by_cases huE : u.2∈E
    · refine ⟨z,?_,?_⟩
      · rw [←hz,←hu]
        exact (hF.iterate (time j)) (hE _ huE)
      · change dist z z≤ε j
        rw [dist_self]
        exact hPos j
    · let w := (F^[time j]) (ζ,e)
      refine ⟨w,(hF.iterate (time j)) (hE _ he),?_⟩
      have h := hGap j u.2 huE
      rw [hu,hz] at h
      change dist z w≤ε j
      rw [Prod.dist_eq]
      apply max_le _ h
      change dist (center j) ((F^[time j]) (ζ,e)).1≤ε j
      rw [baseReturn_first_iterate]
      change dist (center j) (center j)≤ε j
      rw [dist_self]
      exact hPos j
  obtain ⟨a,ha⟩ := vertical_band_mem_closure_of_approx (E := univ) center ε hε
    (Eventually.of_forall fun j y _ => hA j y)
  exact closed_invariant_eq_univ_of_full_fiber p hα hK hF fun y => by
    have h := ha y (mem_univ y)
    rwa [hK.closure_eq] at h

#print axioms denseRange_forward_base
#print axioms closed_invariant_eq_univ_of_full_fiber
#print axioms closed_invariant_eq_univ_of_shrinking_complement

end
end AutonomousStrange.BaseProjective
