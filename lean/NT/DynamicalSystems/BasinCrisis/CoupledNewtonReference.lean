import NT.DynamicalSystems.BasinCrisis.CoupledNewtonStrip

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The analytic fold reference has no shear, height derivative
`-ε` in the physical height parameter, and phase derivative one
in the physical angular parameter. The residuals remain arbitrary. -/
def referenceData (ε : ℝ) (f s t g : A) : CoupledNewtonData A :=
  ⟨0, 0, 0, 0, 0, (-(ε : ℂ)) • 1, 0, 0, 1, f, s, t, g⟩

theorem reference_slow_mean (μ : A →ₗ[ℂ] ℂ) (hμ : μ 1 = 1) (ε : ℝ) (f s t g xm : A) :
    μ ((referenceData ε f s t g).slowColumnM xm) = -(ε : ℂ) := by
  have he : (referenceData ε f s t g).slowColumnM xm = (-(ε : ℂ)) • (1 : A) := by
    change (-(ε : ℂ)) • (1 : A) + 0 * xm = _
    rw [zero_mul, add_zero]
  rw [he, map_smul, hμ, smul_eq_mul, mul_one]

theorem reference_tangent_mean (μ : A →ₗ[ℂ] ℂ) (hμ : μ 1 = 1) (ε : ℝ) (f s t g y : A)
    (K : NewtonSlowReduction A) :
    μ ((referenceData ε f s t g).tangentColumn K y) = 1 := by
  simp [referenceData, tangentColumn, hμ]

/-- At the normalized reference fold the neutral multiplier at height
`z` is `1-2εz`. Its logarithm has derivative `-2ε` at height zero. -/
theorem reference_fold_log_derivative (ε : ℝ) :
    HasDerivAt (fun z : ℂ => Complex.log (1 - (2 * (ε : ℂ)) * z))
      (-(2 * (ε : ℂ))) 0 := by
  have hi : HasDerivAt (fun z : ℂ => 1 - (2 * (ε : ℂ)) * z) (-(2 * (ε : ℂ))) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).const_mul (2 * (ε : ℂ)))
  have hh := (Complex.hasDerivAt_log Complex.one_mem_slitPlane)
  have he : (1 : ℂ) - (2 * (ε : ℂ)) * 0 = 1 := by simp
  have hlog : HasDerivAt Complex.log 1 (1 - (2 * (ε : ℂ)) * 0) := by
    rw [he]
    simpa only [inv_one] using hh
  simpa only [one_mul, Function.comp_def] using hlog.comp 0 hi

/-- The reference response on directions, using the slow component
rather than assuming the reduced mean coefficient as an axiom. -/
def referenceLogResponse {B : Type*} [CommRing B] [Algebra ℂ B]
    (restrict : A →ₗ[ℂ] B) (ε : ℝ) : NewtonDirections A →ₗ[ℂ] B where
  toFun p := (-(2 * (ε : ℂ))) • restrict p.2.1
  map_add' p q := by simp [smul_add]
  map_smul' a p := by simp [smul_smul, mul_comm]

theorem reference_height_mean {B : Type*} [CommRing B] [Algebra ℂ B]
    (restrict : A →ₗ[ℂ] B) (μ : B →ₗ[ℂ] ℂ) (ε : ℝ)
    (pq : NewtonDirections A) (hf : μ (restrict pq.2.1) = 1) :
    μ (referenceLogResponse restrict ε pq) = -(2 * (ε : ℂ)) := by
  change μ ((-(2 * (ε : ℂ))) • restrict pq.2.1) = _
  rw [map_smul, hf, smul_eq_mul, mul_one]

theorem referenceData_map {B : Type*} [CommRing B] [Algebra ℂ B] (ψ : A →ₐ[ℂ] B)
    (ε : ℝ) (f s t g : A) :
    (referenceData ε f s t g).map ψ = referenceData ε (ψ f) (ψ s) (ψ t) (ψ g) := by
  simp only [referenceData, map, map_zero, map_one, map_smul]

set_option maxHeartbeats 1200000 in
/-- At the exact reference normal form all three divisions are justified.
On nearby inputs, the analytic solver still requires control of its
actual response pivots. -/
theorem analytic_reference_newton_solve {R S T H V γ τ α ε : ℝ}
    (hV : 0 < V) (hVH : V < H) (hHT : H ≤ T) (hTS : T < S) (hSR : S < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hε : 0 < ε)
    (Λ : NewtonAnalytic R) (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ.val z‖)
    (f s t : NewtonAnalytic R) (g : NewtonAnalytic H) :
    let ψ := newtonRestrict hSR.le
    let φ := newtonRestrict hTS.le
    let B := referenceData ε f s t 0
    let BT := (B.map ψ).map φ
    let J := referenceLogResponse (newtonRestrict hHT).toLinearMap ε
    ∃ (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic V),
      BT.NewtonTopRows (newtonFast α (φ (ψ Λ))) (newtonCohomology T α) p ∧
      newtonMean hV η = 0 ∧
      newtonCohomology V α η + newtonRestrict hVH.le (J p) = newtonRestrict hVH.le g := by
  let hT : 0 < T := (hV.trans hVH).trans_le hHT
  let ψ := newtonRestrict hSR.le
  let φ := newtonRestrict hTS.le
  let B := referenceData ε f s t 0
  let BT := (B.map ψ).map φ
  let J := referenceLogResponse (newtonRestrict hHT).toLinearMap ε
  have hε' : -(ε : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hε.ne')
  have hSlow : ∀ xm, newtonFast α Λ xm = -B.fm →
      newtonMean (hT.trans (hTS.trans hSR)) (B.slowColumnM xm) ≠ 0 := by
    intro xm _
    show newtonMean (hT.trans (hTS.trans hSR)) ((referenceData ε f s t 0).slowColumnM xm) ≠ 0
    rw [reference_slow_mean _ (newtonMean_one _)]
    exact hε'
  obtain ⟨p0, pq, htop, _, hq, _, _⟩ :=
    analytic_coupled_newton_top hT hTS hSR hγ hα B Λ hΛ hSlow (by
      dsimp only
      intro x0 xm xv _ _ _ yv _ _
      change newtonMean (hT.trans hTS) (((referenceData ε f s t 0).map ψ).tangentColumn _ yv) ≠ 0
      rw [referenceData_map, reference_tangent_mean _ (newtonMean_one _)]
      exact one_ne_zero)
  have hpq : newtonMean (hV.trans hVH) (newtonRestrict hHT pq.2.1) = 1 := hq
  have hJ : newtonMean (hV.trans hVH) (J pq) ≠ 0 := by
    change newtonMean (hV.trans hVH)
      (referenceLogResponse (newtonRestrict hHT).toLinearMap ε pq) ≠ 0
    rw [reference_height_mean _ _ _ _ hpq]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (by exact_mod_cast hε.ne'))
  obtain ⟨q, η, htop', hm, he⟩ := analytic_coupled_newton_finish hV hVH hγ hα BT (φ (ψ Λ)) p0 pq htop J g hJ
  exact ⟨p0 + q • pq, η, htop', hm, he⟩

#print axioms reference_fold_log_derivative
#print axioms reference_slow_mean
#print axioms reference_tangent_mean
#print axioms reference_height_mean
#print axioms analytic_reference_newton_solve

end
end CoupledNewtonData
end BasinCrisis
