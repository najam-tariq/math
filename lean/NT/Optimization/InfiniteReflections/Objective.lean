import NT.Optimization.InfiniteReflections.ReflectionOrder
import NT.Optimization.InfiniteReflections.Interpolation
import NT.Optimization.InfiniteReflections.Curvature

namespace GaoHan

open Set Metric
open scoped ContDiff

noncomputable section

/-- The actual ordinary algorithm, with its strict direct-acceptance
branch, has an infinite regular run once the prescribed word has
isolated departing vertices. The remaining geometric obligation is
existence of such a recurrent nonbacktracking word. -/
theorem strongly_convex_run_of_isolated (w : Word) (hr : recurrent w) (hn : nonbacktracking w)
    (hiso : isolatedVisits (departing w)) :
    ∃ f : E→ℝ, ContDiff ℝ ∞ f ∧ StrongConvexOn univ 1 f ∧
      (∀ c : ℝ, Bornology.IsBounded {x | f x≤c}) ∧
      (∀ n, StrictDirect f (tetra w n) (tetra w (n+1)) (w n)) := by
  have hu (n : ℕ) : ‖departing w n‖=1 := tetra_unit w n (w n)
  obtain ⟨a,ha,hapos,g,hg,hg0,hvals,hge,hcurv⟩ := smooth_interpolant (departing w) hu hiso
  let f (x : E) := ‖x‖^2+g x
  have hf : ContDiff ℝ ∞ f := (contDiff_norm_sq ℝ).add hg
  have hc : StrongConvexOn univ 1 f := small_curvature_strong_convex g hg hcurv
  have h0 : f 0=0 := by simp [f,hg0]
  have hcost (n : ℕ) : f (departing w n)=1+a n := by simp [f,hu,hvals]
  refine ⟨f,hf,hc,?_,strict_direct_every_step hr hn f a ha hapos h0 hcost⟩
  intro c
  apply (Metric.isBounded_closedBall (x:=0)).subset
  intro x hx
  change ‖x‖^2+g x≤c at hx
  have hx' : ‖x‖^2 ≤ c := by linarith [hge x]
  have ht : ‖x‖^2 ≤ max c 0 := hx'.trans (le_max_left _ _)
  change dist x 0 ≤ Real.sqrt (max c 0)
  rw [dist_zero_right]
  rw [←Real.sq_sqrt (le_max_right c 0)] at ht
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ht

#print axioms strongly_convex_run_of_isolated

end
end GaoHan
