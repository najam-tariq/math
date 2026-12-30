import NT.DynamicalSystems.BasinCrisis.NewtonUniformScale
import NT.DynamicalSystems.BasinCrisis.NewtonStartingRoom

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Set Metric
open scoped Topology
noncomputable section

/-- The tangent change used by the scale Taylor estimate is
controlled by the actual embedding change on a wider strip. -/
theorem newton_actual_tangent_cost {s α μ ν R K ρ : ℝ}
    {I : NewtonConjugacyData s α μ ν} {W : NewtonScaleData s α}
    (hRead : NewtonConjugacyReads I) (A : NewtonScaleAmbientReads I W)
    (hSR : s < R) (hGap : 1/((R-s)/2) ≤ K) (hρ : 0 ≤ ρ)
    (hd : DifferentiableOn ℂ (fun z => I.Knew z-I.K z) (fourierStrip R))
    (hb : ∀ z ∈ fourierStrip R, ‖I.Knew z-I.K z‖ ≤ ρ)
    (z : fourierStrip s) :
    ‖A.newTangent z-I.samples.tangent z‖ ≤ K*ρ := by
  have h := ((A.actualTangent z).sub (hRead.tangent z)).deriv
  have hz : |((z:ℂ)+(α:ℂ)).im| ≤ s := by simpa using z.property.le
  have hBound := newton_strip_derivative_bound hSR hd hb hz
  change deriv (fun z => I.Knew z-I.K z) ((z:ℂ)+(α:ℂ)) =
    A.newTangent z-I.samples.tangent z at h
  rw [h] at hBound
  exact hBound.trans (by rw [div_eq_mul_inv,mul_comm]; exact
    mul_le_mul_of_nonneg_right (by simpa only [one_div] using hGap) hρ)

/-- State data observed on a fixed limiting strip. The second entry
retains the embedding derivative, which controls the moving tangent
in the frame neighborhood. -/
abbrev NewtonLimitState (s : ℝ) :=
  BoundedContinuousFunction (fourierStrip s) NewtonFrameVec ×
  BoundedContinuousFunction (fourierStrip s) NewtonFrameVec × StripFunction s × ℂ × ℂ

/-- Supremum displacement on the limiting strip from the actual
embedding, tangent, scale and two parameter changes. -/
theorem newton_limitState_displacement {s K E : ℝ} (hK : 2 ≤ K) (hE : 0 ≤ E)
    {x y : NewtonLimitState s}
    (hEmbedding : ∀ z, ‖y.1 z-x.1 z‖ ≤ K^49*E)
    (hTangent : ∀ z, ‖y.2.1 z-x.2.1 z‖ ≤ K^50*E)
    (hScale : ‖y.2.2.1-x.2.2.1‖ ≤ K^48*E)
    (hHeight : ‖y.2.2.2.1-x.2.2.2.1‖ ≤ K^46*E)
    (hAngle : ‖y.2.2.2.2-x.2.2.2.2‖ ≤ K^46*E) :
    dist x y ≤ K^50*E := by
  have hK₀ : 0 ≤ K := by linarith
  have h1 : ‖y.1-x.1‖ ≤ K^49*E :=
    (BoundedContinuousFunction.norm_le (mul_nonneg (pow_nonneg hK₀ 49) hE)).2 hEmbedding
  have h2 : ‖y.2.1-x.2.1‖ ≤ K^50*E :=
    (BoundedContinuousFunction.norm_le (mul_nonneg (pow_nonneg hK₀ 50) hE)).2 hTangent
  rw [dist_comm,dist_eq_norm]
  change max ‖y.1-x.1‖ (max ‖y.2.1-x.2.1‖ (max ‖y.2.2.1-x.2.2.1‖
    (max ‖y.2.2.2.1-x.2.2.2.1‖ ‖y.2.2.2.2-x.2.2.2.2‖))) ≤ _
  exact max_le (h1.trans (budget_weight_mono hK hE (by decide)))
    (max_le h2 (max_le (hScale.trans (budget_weight_mono hK hE (by decide)))
      (max_le (hHeight.trans (budget_weight_mono hK hE (by decide)))
        (hAngle.trans (budget_weight_mono hK hE (by decide))))))

/-- The Newton tolerance makes the physical increment small at every
mesh index, despite exponential growth of the correction budget. In
particular a fixed ambient Taylor radius can be chosen before the
iteration by taking the initial square-root budget small enough. -/
theorem newton_mesh_physical_increment_small {K₀ a q E : ℝ}
    (hK₀ : 2 ≤ K₀) (ha : 1 ≤ a) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hE : 0 ≤ E) (n : ℕ)
    (hErr : E ≤ newtonTolerance (K₀^114) (a^114) q n) :
    (K₀*a^n)^49*E ≤ q := by
  have hK : 0 < K₀ := by linarith
  have hA : 0 < K₀^114 := pow_pos hK _
  have hb : 1 ≤ a^114 := one_le_pow₀ ha
  have hb₀ : 0 < a^114 := zero_lt_one.trans_le hb
  have he1 := (newtonMesh_common_loss hK.le ha n 49 114).2.1
  have he2 : (K₀*a^n)^49 ≤ K₀^114*(a^114)^n := by
    have hm : K₀^49 ≤ K₀^114 := budget_pow_mono hK₀ (by decide)
    simpa only [max_eq_right (by decide : (49:ℕ) ≤ 114)] using
      he1.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg hb₀.le _))
  calc
    _ ≤ (K₀^114*(a^114)^n)*E := mul_le_mul_of_nonneg_right he2 hE
    _ ≤ (K₀^114*(a^114)^n)*newtonTolerance (K₀^114) (a^114) q n :=
      mul_le_mul_of_nonneg_left hErr (by positivity)
    _ = q^(2^n:ℕ)/a^114 := by
      unfold newtonTolerance
      rw [pow_succ (a^114) n]
      field_simp [hA.ne',hb₀.ne']
    _ ≤ q^(2^n:ℕ) := (div_le_iff₀ hb₀).2 (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (pow_nonneg hq₀ (2^n)))
    _ ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq₀ hq₁ (Nat.one_le_two_pow (n:=n))

/-- Enforce the actual finite polynomial budgets on the geometric
work mesh. Once the admissible steps are produced with these
bounds, the dependent iteration keeps them inside the fixed tube
and converges with both observed residuals zero. -/
theorem newton_paired_mesh_iteration {s : ℝ} {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedAddCommGroup Y₂]
    (x0 : NewtonLimitState s) (E : ℕ → NewtonLimitState s → ℝ)
    (observe : NewtonLimitState s → Y₁ × Y₂)
    (Admissible : ℕ → NewtonLimitState s → Prop)
    (Step : ℕ → NewtonLimitState s → NewtonLimitState s → Prop)
    {r K₀ a : ℝ} (hr : 0 < r) (hK₀ : 2 ≤ K₀) (ha : 1 ≤ a)
    (hStart : Admissible 0 x0) (hCont : ContinuousOn observe (closedBall x0 r))
    (hObs : ∀ n x, Admissible n x → dist x x0 ≤ r → ‖observe x‖ ≤ E n x) :
    ∃ q σ : ℝ, 0 < q ∧ q ≤ 1/2 ∧ 0 < σ ∧ σ ≤ 1/8 ∧
    2*σ ≤ newtonTolerance (K₀^114) (a^114) q 0 ∧
    (E 0 x0 ≤ 2*σ →
      (∀ n x, Admissible n x → dist x x0 ≤ r →
        E n x ≤ newtonTolerance (K₀^114) (a^114) q n →
        ∃ y, Admissible (n+1) y ∧ Step n x y ∧
          dist x y ≤ (K₀*a^n)^50*E n x ∧ E (n+1) y ≤ (K₀*a^n)^114*(E n x)^2) →
      ∃ (x : ℕ → NewtonLimitState s) (xLim : NewtonLimitState s),
        x 0 = x0 ∧
        (∀ n, Admissible n (x n) ∧ Step n (x n) (x (n+1)) ∧
          E n (x n) ≤ newtonTolerance (K₀^114) (a^114) q n ∧ dist (x n) x0 ≤ r) ∧
        Tendsto x atTop (𝓝 xLim) ∧ dist xLim x0 ≤ r ∧ observe xLim=0) := by
  have hK : 0 < K₀ := by linarith
  have hb : 1 ≤ a^114 := one_le_pow₀ ha
  obtain ⟨q,σ,hq,hq₁,hσ,hσ₁,hRoom,hInit⟩ :=
    newton_room_for_seed hr (pow_pos hK 114) hb (pow_nonneg hK.le 50)
  refine ⟨q,σ,hq,hq₁,hσ,hσ₁,hInit,?_⟩
  intro hSeed hStep
  apply newton_tube_iteration x0 (0 : Y₁ × Y₂) E observe Admissible Step
    hr.le (pow_pos hK 114) hb (pow_nonneg hK.le 50) hq.le (by linarith) hRoom (hStart)
    (hSeed.trans hInit) hCont
  · intro n x hx hb
    simpa only [dist_zero_right] using hObs n x hx hb
  · intro n x hx hbx he
    obtain ⟨y,hy,hstep,hyD,hyE⟩ := hStep n x hx hbx he
    have he₀ : 0 ≤ E n x := (norm_nonneg _).trans (hObs n x hx hbx)
    have hl := newtonMesh_common_loss hK.le ha n 50 114
    have h50 : (K₀*a^n)^50 ≤ K₀^50*(a^114)^n := by
      simpa only [max_eq_right (by decide : (50:ℕ) ≤ 114)] using hl.2.1
    have h114 : (K₀*a^n)^114 = K₀^114*(a^114)^n := (newtonMesh_common_loss hK.le ha n 114 114).1
    exact ⟨y,hy,hstep,hyD.trans (mul_le_mul_of_nonneg_right h50 he₀),by simpa only [h114] using hyE⟩

#print axioms newton_actual_tangent_cost
#print axioms newton_limitState_displacement
#print axioms newton_mesh_physical_increment_small
#print axioms newton_paired_mesh_iteration

end
end CoupledNewtonData
end BasinCrisis
