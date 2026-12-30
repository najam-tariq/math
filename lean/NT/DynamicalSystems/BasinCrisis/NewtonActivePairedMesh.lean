import NT.DynamicalSystems.BasinCrisis.NewtonActiveNeighborhood
import NT.DynamicalSystems.BasinCrisis.NewtonDependentStripIteration
import NT.DynamicalSystems.BasinCrisis.NewtonRealLimit

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Set Finset Metric
open scoped Topology ComplexConjugate
noncomputable section

theorem newtonActiveRestrict_real {R s : ℝ} (h : s ≤ R) {x : NewtonLimitState R}
    (hx : x.Real) : (newtonActiveRestrict h x).Real :=
  ⟨fun z => hx.1 (stripInclusion h z),fun z => hx.2.1 (stripInclusion h z),
    fun z => hx.2.2.1 (stripInclusion h z),hx.2.2.2.1,hx.2.2.2.2⟩

theorem newtonActiveSeed_real (s α : ℝ) : (newtonActiveSeed s α).Real := by
  constructor
  · intro z
    change (0:NewtonFrameVec) = star 0
    rw [star_zero]
  · constructor
    · intro z
      change ((1,0,0):NewtonFrameVec) = (conj 1,conj 0,conj 0)
      simp
    · refine ⟨fun _ => ?_,?_,Complex.conj_ofReal α⟩
      · change (0:ℂ) = conj 0
        simp
      · change conj (0:ℂ) = 0
        simp

theorem newtonMesh_succ_le (s : ℝ) {w : ℝ} (hw : 0 < w) (n : ℕ) :
    newtonMeshWidth s w (n+1) ≤ newtonMeshWidth s w n :=
  (sub_pos.mp (newtonMesh_gap_pos s hw n)).le

set_option maxHeartbeats 1700000 in
/-- Conditional convergence for the paired real Newton steps,
with the analytic neighborhood measured on every active work strip.
The common limiting strip is only used for convergence and reading
the residuals. -/
theorem newton_active_paired_mesh_iteration {s w α : ℝ} (hw : 0 < w)
    {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedAddCommGroup Y₂]
    (E : ∀ n, NewtonLimitState (newtonMeshWidth s w n) → ℝ)
    (observe : NewtonLimitState s → Y₁ × Y₂)
    (Admissible : ∀ n, NewtonLimitState (newtonMeshWidth s w n) → Prop)
    (Step : ∀ n, NewtonLimitState (newtonMeshWidth s w n) →
      NewtonLimitState (newtonMeshWidth s w (n+1)) → Prop)
    {r K₀ a : ℝ} (hr : 0 < r) (hK₀ : 2 ≤ K₀) (ha : 1 ≤ a)
    (hStart : Admissible 0 (newtonActiveSeed (newtonMeshWidth s w 0) α))
    (hCont : ContinuousOn observe (closedBall (newtonActiveSeed s α) r))
    (hObs : ∀ n x, Admissible n x → x.Real →
      dist x (newtonActiveSeed (newtonMeshWidth s w n) α) ≤ r →
      ‖observe (newtonActiveRestrict (newtonMesh_lower s hw n).le x)‖ ≤ E n x) :
    ∃ q σ : ℝ, 0 < q ∧ q ≤ 1/2 ∧ 0 < σ ∧ σ ≤ 1/8 ∧
      2*σ ≤ newtonTolerance (K₀^114) (a^114) q 0 ∧
    (E 0 (newtonActiveSeed (newtonMeshWidth s w 0) α) ≤ 2*σ →
      (∀ n x, Admissible n x → x.Real → dist x (newtonActiveSeed (newtonMeshWidth s w n) α) ≤ r →
        E n x ≤ newtonTolerance (K₀^114) (a^114) q n →
        ∃ y, Admissible (n+1) y ∧ y.Real ∧ Step n x y ∧
          dist (newtonActiveRestrict (newtonMesh_succ_le s hw n) x) y ≤ (K₀*a^n)^50*E n x ∧
          E (n+1) y ≤ (K₀*a^n)^114*(E n x)^2) →
      ∃ (x : ∀ n, NewtonLimitState (newtonMeshWidth s w n)) (xLim : NewtonLimitState s),
        x 0 = newtonActiveSeed (newtonMeshWidth s w 0) α ∧
        (∀ n, Admissible n (x n) ∧ (x n).Real ∧ Step n (x n) (x (n+1)) ∧
          E n (x n) ≤ newtonTolerance (K₀^114) (a^114) q n ∧
          dist (x n) (newtonActiveSeed (newtonMeshWidth s w n) α) ≤ r) ∧
        Tendsto (fun n => newtonActiveRestrict (newtonMesh_lower s hw n).le (x n)) atTop (𝓝 xLim) ∧
        xLim.Real ∧ dist xLim (newtonActiveSeed s α) ≤ r ∧ observe xLim = 0) := by
  let R (n : ℕ) := newtonMeshWidth s w n
  let seed (n : ℕ) := newtonActiveSeed (R n) α
  let φ (n : ℕ) := newtonActiveRestrict (newtonMesh_succ_le s hw n)
  let ψ (n : ℕ) := newtonActiveRestrict (newtonMesh_lower s hw n).le
  have hK : 0 < K₀ := by linarith
  have hb : 1 ≤ a^114 := one_le_pow₀ ha
  obtain ⟨q,σ,hq,hq₁,hσ,hσ₁,hRoom,hInit⟩ :=
    newton_room_for_seed hr (pow_pos hK 114) hb (pow_nonneg hK.le 50)
  refine ⟨q,σ,hq,hq₁,hσ,hσ₁,hInit,?_⟩
  intro hInitial hSteps
  have hs₀ : ψ 0 (seed 0) = newtonActiveSeed s α := newtonActiveSeed_restrict _ _
  have hCont' : ContinuousOn observe (closedBall (ψ 0 (seed 0)) r) := hs₀.symm ▸ hCont
  have hObs' (n : ℕ) (x : NewtonLimitState (R n)) (hx : Admissible n x ∧ x.Real)
      (hd : dist x (seed n) ≤ r) : dist (observe (ψ n x)) 0 ≤ E n x := by
    rw [dist_zero_right]
    exact hObs n x hx.1 hx.2 hd
  have hStep' (n : ℕ) (x : NewtonLimitState (R n)) (hx : Admissible n x ∧ x.Real)
      (hd : dist x (seed n) ≤ r) (he : E n x ≤ newtonTolerance (K₀^114) (a^114) q n) :
      ∃ y, (Admissible (n+1) y ∧ y.Real) ∧ Step n x y ∧
        dist (φ n x) y ≤ K₀^50*(a^114)^n*E n x ∧
        E (n+1) y ≤ K₀^114*(a^114)^n*(E n x)^2 := by
    obtain ⟨y,hy,hyr,hs,hyD,hyE⟩ := hSteps n x hx.1 hx.2 hd he
    have he₀ := dist_nonneg.trans (hObs' n x hx hd)
    have h50 : (K₀*a^n)^50 ≤ K₀^50*(a^114)^n := by
      simpa only [max_eq_right (by decide : (50:ℕ) ≤ 114)] using
        (newtonMesh_common_loss hK.le ha n 50 114).2.1
    have h114 : (K₀*a^n)^114 = K₀^114*(a^114)^n := (newtonMesh_common_loss hK.le ha n 114 114).1
    exact ⟨y,⟨hy,hyr⟩,hs,hyD.trans (mul_le_mul_of_nonneg_right h50 he₀),by simpa only [h114] using hyE⟩
  obtain ⟨x,xLim,h0,hx,hlim,hd,hzero⟩ := newton_restricting_iteration seed φ ψ
    (fun _ => newtonActiveRestrict_dist_le _) (fun _ => newtonActiveSeed_restrict _ _)
    (fun _ => newtonActiveRestrict_dist_le _) (fun _ => newtonActiveRestrict_comp _ _)
    0 E observe (fun n x => Admissible n x ∧ x.Real) Step
    (pow_pos hK 114) hb (pow_nonneg hK.le 50) hq.le (by linarith) hRoom
    ⟨hStart,newtonActiveSeed_real _ _⟩ (hInitial.trans hInit) hCont' hObs' hStep'
  have hsum := newtonGeometric_displacement_sum
    (show 0 ≤ K₀^50/(K₀^114*a^114) by positivity) hq.le (show q < 1 by linarith)
  have hbudget (n : ℕ) : (∑ j ∈ range n, (K₀^50/(K₀^114*a^114))*q^(j+1)) ≤ r :=
    (hsum.summable.sum_le_tsum (range n) (fun j _ => by positivity)).trans (hsum.tsum_eq.symm ▸ hRoom)
  refine ⟨x,xLim,h0,fun n => ⟨(hx n).1.1,(hx n).1.2,(hx n).2.1,(hx n).2.2.1,
    (hx n).2.2.2.trans (hbudget n)⟩,hlim,?_,hs₀ ▸ hd,hzero⟩
  exact NewtonLimitState.real_of_tendsto hlim
    (Eventually.of_forall fun n => newtonActiveRestrict_real _ (hx n).1.2)

#print axioms newtonActiveRestrict_real
#print axioms newton_active_paired_mesh_iteration

end
end CoupledNewtonData
end BasinCrisis
