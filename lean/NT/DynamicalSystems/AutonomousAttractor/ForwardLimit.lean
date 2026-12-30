import NT.DynamicalSystems.AutonomousAttractor.ResponseGraph

namespace AutonomousStrange

open Filter Set Function
open scoped Topology

variable {X : Type*} [MetricSpace X]

def ForwardMinimal (F : X→X) : Prop :=
  ∀ x, Dense (range fun n : ℕ => (F^[n]) x)

theorem forwardMinimal_cluster {F : X→X} (h : ForwardMinimal F) (x z : X) :
    MapClusterPt z atTop (fun n : ℕ => (F^[n]) x) := by
  rw [mapClusterPt_atTop_iff_forall_mem_closure]
  intro k
  have hs : (range fun n : ℕ => (F^[n]) ((F^[k]) x)) ⊆
      (fun n : ℕ => (F^[n]) x) '' Ici k := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+k,by change k≤n+k; omega,Function.iterate_add_apply F n k x⟩
  exact closure_mono hs (h ((F^[k]) x) z)

/-- A vanishing distance between two sequences identifies their
cluster sets. -/
theorem cluster_of_distance_zero {Y : Type*} [MetricSpace Y]
    {u v : ℕ→Y} {z : Y} (hz : MapClusterPt z atTop u)
    (h : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)) :
    MapClusterPt z atTop v := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at hz ⊢
  intro ε hε
  have hδ := half_pos hε
  have hn : ∀ᶠ n in atTop, dist (u n) (v n)<ε/2 :=
    h.eventually (gt_mem_nhds hδ)
  apply ((hz (ε/2) hδ).and_eventually hn).mono
  intro n hN
  have htri := dist_triangle (v n) (u n) z
  rw [dist_comm (v n) (u n)] at htri
  exact Metric.mem_ball.mpr (by linarith only [htri,Metric.mem_ball.mp hN.1,hN.2])

/-- With a forward-minimal base the graph is the entire forward
limit set, the same for every starting point of the affine
response map. -/
theorem graph_is_full_forward_limit {ρ M : ℝ} (F : X≃ₜ X) (hmin : ForwardMinimal (F : X→X))
    (hρ₀ : 0≤ρ) (hρ₁ : ρ<1) {h : X→ℝ} (hh : Continuous h) (hM : ∀ x, |h x|≤M)
    (p : X×ℝ) :
    {z | MapClusterPt z atTop (fun n : ℕ => (responseMap F ρ h)^[n] p)}=
      range (fun x => (x,responseGraph F ρ h x)) := by
  let G := responseGraph F ρ h
  let u : ℕ→X×ℝ := fun n => (responseMap F ρ h)^[n] p
  let v : ℕ→X×ℝ := fun n => ((F^[n]) p.1,G ((F^[n]) p.1))
  have hG : Continuous G := responseGraph_continuous F hρ₀ hρ₁ hh hM
  have hdist : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) := by
    have hd := (response_defect_tendsto_zero F hρ₀ hρ₁ h hM p).abs
    rw [abs_zero] at hd
    apply hd.congr'
    refine Eventually.of_forall fun n => ?_
    unfold u v G
    simp only [Prod.dist_eq,responseMap_iterate_base,dist_self,Real.dist_eq]
    rw [max_eq_right (abs_nonneg _)]
  have hclosed : IsClosed (range (fun x => (x,G x))) := by
    rw [show range (fun x => (x,G x))={z : X×ℝ | z.2=G z.1} by
      ext z; constructor
      · rintro ⟨x,rfl⟩
        rfl
      · intro h; exact ⟨z.1,Prod.ext rfl h.symm⟩]
    exact isClosed_eq continuous_snd (hG.comp continuous_fst)
  ext z
  constructor
  · intro hz
    have ha : MapClusterPt z atTop v := cluster_of_distance_zero hz hdist
    exact hclosed.mem_of_mapClusterPt ha (Eventually.of_forall fun n => ⟨(F^[n]) p.1,rfl⟩)
  · rintro ⟨x,rfl⟩
    have ha := (forwardMinimal_cluster hmin p.1 x).continuousAt_comp
      ((continuous_id.prodMk hG).continuousAt)
    exact cluster_of_distance_zero ha (by simpa only [dist_comm] using hdist)

#print axioms graph_is_full_forward_limit

end AutonomousStrange
