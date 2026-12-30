import NT.DynamicalSystems.BasinCrisis.NewtonReadAnalyticLimit
import NT.DynamicalSystems.BasinCrisis.NewtonActivePairedMesh
import NT.DynamicalSystems.BasinCrisis.NewtonSampledReality

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Finset Set Metric
open scoped Topology ComplexConjugate
noncomputable section

/-- Iterate actual realized analytic data. The stage type can
retain its ambient path and all its residual certificates; the
metric and the convergence are needed only for the observations. -/
theorem newton_realized_mesh_sequence {s α D : ℝ} (width : ℕ → ℝ)
    (hNL : ∀ n, width (n+1) ≤ width n) (hLL : ∀ n, s ≤ width n)
    {Y : ℕ → Type*} (view : ∀ n, Y n → NewtonLimitState (width n))
    (link : ∀ n, Y n → Y (n+1) → Prop)
    (x₀ : Y 0) (hInit : view 0 x₀ = newtonActiveSeed (width 0) α)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hsum : Summable a) (hD : ∑' n, a n ≤ D)
    (hStep : ∀ n (x : Y n), dist (view n x) (newtonActiveSeed (width n) α) ≤
      ∑ i ∈ range n, a i →
      ∃ y : Y (n+1), dist (newtonActiveRestrict (hNL n) (view n x)) (view (n+1) y) ≤ a n ∧
        link n x y)
    (hAnalytic : ∀ n (x : Y n), (newtonActiveRestrict (hLL n) (view n x)).AnalyticTrace)
    (hReal : ∀ n (x : Y n), (view n x).Real) :
    ∃ (x : ∀ n, Y n) (xLim : NewtonLimitState s), x 0 = x₀ ∧
      (∀ n, dist (view n (x n)) (newtonActiveSeed (width n) α) ≤ ∑ i ∈ range n, a i) ∧
      Tendsto (fun n => newtonActiveRestrict (hLL n) (view n (x n))) atTop (𝓝 xLim) ∧
      xLim.Real ∧ Nonempty xLim.AnalyticRead ∧ dist xLim (newtonActiveSeed s α) ≤ D ∧
      ∀ n, link n (x n) (x (n+1)) := by
  let B (n : ℕ) := ∑ i ∈ range n, a i
  let seed (n : ℕ) := newtonActiveSeed (width n) α
  let φ (n : ℕ) := newtonActiveRestrict (hNL n)
  let ψ (n : ℕ) := newtonActiveRestrict (hLL n)
  let S (n : ℕ) := {x : Y n // dist (view n x) (seed n) ≤ B n}
  let y₀ : S 0 := ⟨x₀,by simp [hInit,seed,B]⟩
  have hnext (n : ℕ) (x : S n) : ∃ y : S (n+1), dist (φ n (view n x.val)) (view (n+1) y.val) ≤ a n ∧ link n x.val y.val := by
    obtain ⟨y,hy,hlink⟩ := hStep n x.val x.property
    refine ⟨⟨y,?_⟩,hy,hlink⟩
    have hseed : φ n (seed n) = seed (n+1) := newtonActiveSeed_restrict _ _
    change dist (view (n+1) y) (seed (n+1)) ≤ ∑ i ∈ range (n+1), a i
    rw [← hseed,sum_range_succ]
    calc
      _ ≤ dist (view (n+1) y) (φ n (view n x.val)) + dist (φ n (view n x.val)) (φ n (seed n)) :=
        dist_triangle _ _ _
      _ ≤ a n + B n := add_le_add (by simpa only [dist_comm] using hy)
        ((newtonActiveRestrict_dist_le _ _ _).trans x.property)
      _ = _ := add_comm _ _
  let v : ∀ n, S n := fun n => Nat.rec y₀ (fun n x => (hnext n x).choose) n
  let x (n : ℕ) := (v n).val
  let z (n : ℕ) := ψ n (view n (x n))
  have hz (n : ℕ) : dist (z n) (z (n+1)) ≤ a n := by
    change dist (ψ n (view n (x n))) (ψ (n+1) (view (n+1) (x (n+1)))) ≤ a n
    have he : ψ (n+1) (φ n (view n (x n))) = ψ n (view n (x n)) :=
      newtonActiveRestrict_comp _ _ _
    rw [← he]
    exact (newtonActiveRestrict_dist_le _ _ _).trans ((hnext n (v n)).choose_spec.1)
  obtain ⟨xLim,hLim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable a hz hsum)
  have hnear (n : ℕ) : dist (z n) (newtonActiveSeed s α) ≤ D := by
    have he : ψ n (seed n) = newtonActiveSeed s α := newtonActiveSeed_restrict _ _
    rw [← he]
    exact (newtonActiveRestrict_dist_le _ _ _).trans
      ((v n).property.trans ((hsum.sum_le_tsum (range n) (fun i _ => ha i)).trans hD))
  exact ⟨x,xLim,rfl,fun n => (v n).property,hLim,
    NewtonLimitState.real_of_tendsto hLim (Eventually.of_forall
      fun n => newtonActiveRestrict_real _ (hReal n (x n))),
    NewtonLimitState.analyticRead_of_tendsto hLim (fun n => hAnalytic n (x n)),
    isClosed_closedBall.mem_of_tendsto hLim (Eventually.of_forall hnear),
    fun n => (hnext n (v n)).choose_spec.2⟩

private theorem realAnalytic_eval {s : ℝ} {f : NewtonAnalytic s} (hf : NewtonStripReal f)
    (z : fourierStrip s) : f.val (newtonConjPoint s z) = conj (f.val z) := by
  have he := congrArg (fun f : NewtonAnalytic s => f.val z) hf
  change conj (f.val (newtonConjPoint s z)) = f.val z at he
  have h := congrArg conj he
  simpa only [Complex.conj_conj] using h

private theorem realVector_observation {s : ℝ} {k : NewtonAnalyticVector s} (hk : NewtonVectorReal k)
    (z : fourierStrip s) : newtonVectorBounded k (newtonConjPoint s z) = star (newtonVectorBounded k z) :=
  Prod.ext (realAnalytic_eval hk.1 z)
    (Prod.ext (realAnalytic_eval hk.2.1 z) (realAnalytic_eval hk.2.2 z))

theorem newtonActiveSample_real {R s : ℝ} (h : s < R) {k : NewtonAnalyticVector R}
    {u : NewtonAnalytic s} {μ ν : ℂ}
    (hk : NewtonVectorReal k) (hu : NewtonStripReal u) (hμ : conj μ = μ) (hν : conj ν = ν) :
    (newtonActiveSample h k u μ ν).Real :=
  ⟨realVector_observation (newtonVectorReal_restrict h.le hk),
    realVector_observation (newtonLiftTangent_real h hk),realAnalytic_eval hu,hμ,hν⟩

#print axioms newtonActiveSample_real
#print axioms newton_realized_mesh_sequence

end
end CoupledNewtonData
end BasinCrisis
