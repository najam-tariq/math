import NT.Optimization.InfiniteReflections.OrthogonalFrames
import NT.Optimization.InfiniteReflections.Interpolation

namespace GaoHan

open Set Filter Metric
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

/-- A convergent sequence of starting frames pushes every accumulation
point into the closed limiting shape. A point outside that shape is
separated from the tail, and distinctness removes the finite prefix. -/
theorem isolated_of_frame_limit (p : ℕ→E) (q : ℕ→O) (Q : O) (C : Set E)
    (hpinj : Function.Injective p) (hC : IsClosed C)
    (hQ : Tendsto q atTop (𝓝 Q))
    (hmem : ∀ n, (q n)⁻¹ • p n∈C)
    (hout : ∀ n, Q⁻¹ • p n∉C) : isolatedVisits p := by
  intro i
  let F : O×E→E := fun u=>u.1⁻¹ • u.2
  have hF : Continuous F :=
    frame_continuous.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
  have hgood : (Q,p i)∈F ⁻¹' Cᶜ := hout i
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((hC.isOpen_compl.preimage hF).mem_nhds hgood)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hQ δ hδ
  let B := p '' ((↑(Finset.range N) : Set ℕ) \ {i})
  have hB : B.Finite := ((Finset.range N).finite_toSet.subset Set.diff_subset).image _
  have hfree : p i∉B := by
    rintro ⟨j,hj,he⟩
    have hj' : j∉({i}:Set ℕ) := hj.2
    exact hj' (Set.mem_singleton_iff.mpr (hpinj he))
  obtain ⟨ρ,hρ,havoid⟩ := Metric.mem_nhds_iff.mp (hB.isClosed.isOpen_compl.mem_nhds hfree)
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  intro m hmi
  by_contra! hh
  by_cases hmn : m < N
  · have hb : p m∈B := ⟨m,⟨Finset.mem_range.mpr hmn,by simpa using hmi⟩,rfl⟩
    apply havoid _ hb
    exact hh.trans_le (min_le_right _ _)
  · have hp : (q m,p m)∈ball (Q,p i) δ := by
      change dist (q m,p m) (Q,p i)<δ
      rw [Prod.dist_eq]
      exact max_lt (hN m (le_of_not_gt hmn)) (hh.trans_le (min_le_left _ _))
    exact (hball hp) (hmem m)

#print axioms isolated_of_frame_limit

end
end GaoHan
