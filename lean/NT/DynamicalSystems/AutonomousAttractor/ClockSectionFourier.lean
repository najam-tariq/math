import NT.DynamicalSystems.AutonomousAttractor.ClockCocycle

namespace AutonomousStrange

open MeasureTheory Set Filter Function AddCircle
open scoped BigOperators Topology ENNReal
noncomputable section

/-- The manuscript uses the probability Haar measure on each unit
circle. On the unit circle this is Mathlib's ordinary volume. -/
theorem unitCircle_haar_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  simpa only [ENNReal.ofReal_one,one_smul] using
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ))).symm

theorem unitFourier_mul_add (k : ℤ) (x y : UnitAddCircle) :
    fourier k (x+y) = fourier k x * fourier k y := by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem unitFourier_ofReal (k : ℤ) (x : ℝ) :
    fourier k (x:UnitAddCircle) = clockCharacter ((k:ℝ)*x) := by
  rw [fourier_coe_apply]
  unfold clockCharacter
  push_cast
  rw [div_one]
  congr 1
  ring

theorem norm_unitFourier (k : ℤ) (x : UnitAddCircle) : ‖fourier k x‖=1 := by
  rw [fourier_apply,Circle.norm_coe]

/-- In the product we store the roof coordinate first and Fourier-transform
the second coordinate. -/
def sectionFourier (v : UnitAddCircle × UnitAddCircle → ℂ) (k : ℤ)
    (φ : UnitAddCircle) : ℂ :=
  ∫ θ : UnitAddCircle, fourier (-k) θ * v (φ,θ)

theorem sectionFourier_integrable {v : UnitAddCircle × UnitAddCircle → ℂ}
    (hv : Integrable v (volume.prod volume)) (k : ℤ) : Integrable (sectionFourier v k) := by
  have hsm : AEStronglyMeasurable
      (fun x : UnitAddCircle × UnitAddCircle => fourier (-k) x.2) (volume.prod volume) :=
    ((fourier (-k)).continuous.comp continuous_snd).aestronglyMeasurable
  have h := hv.bdd_smul (𝕜 := ℂ) (φ := fun x => fourier (-k) x.2) 1 hsm
    (Eventually.of_forall (fun x => le_of_eq (norm_unitFourier (-k) x.2)))
  exact h.integral_prod_left

theorem section_sections_memLp_two {v : UnitAddCircle × UnitAddCircle → ℂ}
    (hv : MemLp v 2 (volume.prod volume)) :
    ∀ᵐ φ : UnitAddCircle ∂volume, MemLp (fun θ : UnitAddCircle => v (φ,θ)) 2 volume := by
  have hI := (MemLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) hv).prod_right_ae
  have hSq : Integrable (fun p => ‖v p‖^2) (volume.prod volume) :=
    MemLp.integrable_norm_pow (p := 2) hv (by decide)
  filter_upwards [hI,hSq.prod_right_ae] with φ h₁ h₂
  exact (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mpr h₂

theorem unitFourier_complete {f : UnitAddCircle→ℂ}
    (hf : MemLp f 2 volume) (hZero : ∀ k : ℤ, (∫ θ, fourier (-k) θ*f θ) = 0) :
    f =ᵐ[volume] fun _ => 0 := by
  have h : MemLp f 2 AddCircle.haarAddCircle := hf.haarAddCircle
  let F := h.toLp f
  have hF : ∀ k : ℤ, fourierCoeff (T:=1) (⇑F) k = 0 := by
    intro k
    have hA : fourierCoeff (T:=1) (⇑F) = fourierCoeff f :=
      fourierCoeff_congr_ae h.coeFn_toLp
    rw [hA,fourierCoeff,unitCircle_haar_eq_volume]
    exact hZero k
  have hFzero : F = 0 := by
    apply (fourierBasis (T:=1)).repr.injective
    apply lp.ext
    funext k
    rw [fourierBasis_repr, hF,map_zero]
    rfl
  have hh : (fun _ : UnitAddCircle => (0:ℂ)) =ᵐ[AddCircle.haarAddCircle] f :=
    (Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle).symm.trans (hFzero ▸ h.coeFn_toLp)
  rw [unitCircle_haar_eq_volume] at hh
  exact hh.symm

theorem sectionFourier_complete {v : UnitAddCircle × UnitAddCircle → ℂ}
    (hv : MemLp v 2 (volume.prod volume))
    (hz : ∀ k : ℤ, sectionFourier v k =ᵐ[volume] fun _ => 0) :
    v =ᵐ[volume.prod volume] fun _ => 0 := by
  have hSect := section_sections_memLp_two hv
  have hAll : ∀ᵐ φ : UnitAddCircle ∂volume, ∀ k : ℤ, sectionFourier v k φ = 0 :=
    ae_all_iff.mpr hz
  have hRight : ∀ᵐ φ : UnitAddCircle ∂volume, ∀ᵐ θ : UnitAddCircle ∂volume, v (φ,θ) = 0 := by
    filter_upwards [hSect,hAll] with φ h₁ h₂
    exact unitFourier_complete h₁ h₂
  have hvi := MemLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) hv
  have hIntZero : (∫ p, ‖v p‖ ∂(volume.prod volume)) = 0 := by
    rw [integral_prod _ hvi.norm]
    have ha : (fun φ : UnitAddCircle => ∫ θ : UnitAddCircle, ‖v (φ,θ)‖)
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hRight] with φ hh
      have hEq : (fun θ : UnitAddCircle => ‖v (φ,θ)‖) =ᵐ[volume] fun _ => (0:ℝ) := by
        filter_upwards [hh] with θ ht
        rw [ht,norm_zero]
      rw [integral_congr_ae hEq,integral_zero]
    rw [integral_congr_ae ha,integral_zero]
  have hNorm := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun p => norm_nonneg (v p)) hvi.norm).mp hIntZero
  filter_upwards [hNorm] with p hp
  exact norm_eq_zero.mp hp

/-- Disintegrating the two-circle equation in the first variable and
integrating against a character in the second gives the scalar cocycle,
with phase kα. -/
theorem sectionFourier_cocycle
    (q : ℕ→ℕ) (α β c freq : ℝ) {v : UnitAddCircle × UnitAddCircle → ℂ}
    (hv : ∀ᵐ p ∂(volume.prod volume), v (p.1+(β:UnitAddCircle),p.2+(α:UnitAddCircle)) =
      clockCharacter (freq*circleRoof q c p.1)*v p) (k : ℤ) :
    ∀ᵐ φ : UnitAddCircle ∂volume, sectionFourier v k (φ+(β:UnitAddCircle)) =
      clockCharacter (freq*circleRoof q c φ-(k:ℝ)*α)*sectionFourier v k φ := by
  filter_upwards [Measure.ae_ae_of_ae_prod hv] with φ hφ
  unfold sectionFourier
  rw [← integral_add_right_eq_self _ (α:UnitAddCircle)]
  have hInt : (∫ θ : UnitAddCircle,
        fourier (-k) (θ+(α:UnitAddCircle)) * v (φ+(β:UnitAddCircle), θ+(α:UnitAddCircle))) =
      ∫ θ : UnitAddCircle, clockCharacter (freq*circleRoof q c φ-(k:ℝ)*α) *
        (fourier (-k) θ*v (φ,θ)) := by
    apply integral_congr_ae
    filter_upwards [hφ] with θ hθ
    rw [unitFourier_mul_add,unitFourier_ofReal,hθ,sub_eq_add_neg,clockCharacter_add]
    push_cast
    ring_nf
  rw [hInt]
  exact integral_const_mul _ _

/-- The manuscript's exact two-circle section equation has no nonzero
square-integrable solution at a nonzero frequency. -/
theorem ClockDenominators.section_cocycle_ae_zero (d : ClockDenominators)
    (hβ : Irrational d.beta) (α : ℝ) {c freq : ℝ} (hc : c≠0) (hfreq : freq≠0)
    (v : UnitAddCircle × UnitAddCircle → ℂ) (hv : MemLp v 2 (volume.prod volume))
    (heq : ∀ᵐ p ∂(volume.prod volume),
      v (p.1+(d.beta:UnitAddCircle),p.2+(α:UnitAddCircle)) =
        clockCharacter (freq*circleRoof d.q c p.1)*v p) :
    v =ᵐ[volume.prod volume] fun _ => 0 := by
  apply sectionFourier_complete hv
  intro k
  exact d.circle_cocycle_ae_zero_of_irrational hβ hc hfreq ((k:ℝ)*α) (sectionFourier v k)
    (sectionFourier_integrable (MemLp.integrable (by norm_num : (1:ℝ≥0∞)≤2) hv) k)
    (sectionFourier_cocycle d.q α d.beta c freq heq k)

#print axioms sectionFourier_complete
#print axioms sectionFourier_cocycle
#print axioms ClockDenominators.section_cocycle_ae_zero

end
end AutonomousStrange
