import NT.GeometryAndTopology.LengthContinuation.CoverBridge
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace FGLength

open ModularGroup UpperHalfPlane Complex Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Pointwise

noncomputable section

def tileBox : Set ℍ := {z | z.re ∈ Icc (-6:ℝ) 6 ∧ (1/2:ℝ)<z.im}

private def dens (y : ℝ) : ℝ≥0∞ := ↑((1 / ‖y‖₊) ^ 2 : ℝ≥0)

private theorem dens_lintegral_finite :
    (∫⁻ y : ℝ in Ioi (1/2:ℝ), dens y) < ∞ := by
  have hintegrable := integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num)
    (c:=(1/2:ℝ)) (by norm_num)
  have he :
      (∫⁻ y : ℝ in Ioi (1/2:ℝ), dens y) =
      ∫⁻ y : ℝ in Ioi (1/2:ℝ), ENNReal.ofReal (y^(-2:ℝ)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy₀ : 0<y := (by norm_num : (0:ℝ)<1/2).trans hy
    change dens y = ENNReal.ofReal (y^(-2:ℝ))
    have hpow : y^(-2:ℝ)=(y^ (2:ℕ))⁻¹ := by
      rw [show (-2:ℝ)= -((2:ℕ):ℝ) by norm_num,Real.rpow_neg hy₀.le,Real.rpow_natCast]
    rw [hpow]
    have hy' : y^2=(↑(‖y‖₊^2) : ℝ) := by
      simp [Real.norm_eq_abs,abs_of_pos hy₀]
    rw [hy',←NNReal.coe_inv,ENNReal.ofReal_coe_nnreal]
    simp [dens,one_div,inv_pow]
  rw [he]
  exact hintegrable.setLIntegral_lt_top

private theorem tileBox_finite : volume tileBox < ∞ := by
  let K : Set (ℝ×ℝ) := Icc (-6:ℝ) 6 ×ˢ Ioi (1/2:ℝ)
  have hsub : (UpperHalfPlane.coe '' tileBox) ⊆ Complex.measurableEquivRealProd ⁻¹' K := by
    rintro z ⟨w,hw,rfl⟩
    exact hw
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have hp := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun p=>dens p.2) K
  change (∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' K, dens z.im)<∞
  rw [show (∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' K, dens z.im) =
      ∫⁻ p : ℝ×ℝ in K,dens p.2 from hp]
  have hmeas : Measurable (fun p : ℝ×ℝ=>dens p.2) := by unfold dens; fun_prop
  change (∫⁻ p in Icc (-6:ℝ) 6 ×ˢ Ioi (1/2:ℝ),dens p.2
      ∂(volume : Measure ℝ).prod (volume : Measure ℝ))<∞
  rw [MeasureTheory.setLIntegral_prod _ hmeas.aemeasurable]
  change (∫⁻ _ : ℝ in Icc (-6:ℝ) 6, (∫⁻ y : ℝ in Ioi (1/2:ℝ), dens y))<∞
  rw [MeasureTheory.lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top dens_lintegral_finite measure_Icc_lt_top

theorem modular_half_lt_im {y : ℍ} (hy : y∈ModularGroup.fd) : (1/2:ℝ)<y.im := by
  have hn : (1:ℝ)≤Complex.normSq (y:ℂ) := hy.1
  have hr : |y.re|≤(1/2:ℝ) := hy.2
  rw [Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im] at hn
  have hr' := abs_le.mp hr
  have hp := y.im_pos
  by_contra! h
  have hxr : 0 ≤ ((1/2:ℝ)-y.re)*(y.re+1/2) :=
    mul_nonneg (by linarith [hr'.2]) (by linarith [hr'.1])
  have hyr : 0 ≤ ((1/2:ℝ)-y.im)*(y.im+1/2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hxr,hyr]

theorem shifted_fd_mem_box (i : Fin 6) {y : ℍ} (hy : y∈ModularGroup.fd) :
    (T^i.val) • y ∈ tileBox := by
  have hr := abs_le.mp hy.2
  change ((T^i.val) • y : ℍ).re ∈ Icc (-6:ℝ) 6 ∧ (1/2:ℝ)<((T^i.val) • y : ℍ).im
  simp only [← zpow_natCast,ModularGroup.re_T_zpow_smul,ModularGroup.im_T_zpow_smul]
  push_cast
  have h₀ : (0:ℝ) ≤ (i.val:ℝ) := by positivity
  have h₁ : (i.val:ℝ) ≤ 5 := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  exact ⟨⟨by linarith [hr.1],by linarith [hr.2]⟩,modular_half_lt_im hy⟩

/-- A single set of finite hyperbolic area meets every orbit of the
actual real starting representation. -/
theorem real_start_finite_area_cover :
    ∃ K : Set ℍ, volume K<∞ ∧ ∀ z : ℍ, ∃ w : FreeGroup Bool, ∃ y∈K, z=realLift w • y := by
  refine ⟨tileBox,tileBox_finite,?_⟩
  intro z
  obtain ⟨i,w,y,hy,h⟩ := real_start_six_tiles z
  exact ⟨w,T^i.val • y,shifted_fd_mem_box i hy,h⟩

#print axioms real_start_finite_area_cover

end
end FGLength
