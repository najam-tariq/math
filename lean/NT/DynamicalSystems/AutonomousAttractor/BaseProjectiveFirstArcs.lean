import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalStart

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

def halfAngleCut (r : ℝ) : ℝ := Real.arcsin r/Real.pi

theorem halfAngleCut_mem {r : ℝ} (hr : 0≤r) : halfAngleCut r ∈ Icc 0 (1/2:ℝ) := by
  have h₁ : 0≤Real.arcsin r := Real.arcsin_nonneg.mpr hr
  have h₂ := Real.arcsin_le_pi_div_two r
  exact ⟨div_nonneg h₁ Real.pi_pos.le,(div_le_iff₀ Real.pi_pos).mpr (by linarith)⟩

private theorem sin_halfAngleCut {r : ℝ} (h₀ : 0≤r) (h₁ : r≤1) :
    Real.sin (Real.pi*halfAngleCut r) = r := by
  unfold halfAngleCut
  rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  exact Real.sin_arcsin (by linarith) h₁

private theorem sin_halfAngle_mono :
    StrictMonoOn (fun u : ℝ => Real.sin (Real.pi*u)) (Icc (-1/2 : ℝ) (1/2)) := by
  intro u hu v hv h
  refine Real.strictMonoOn_sin ?_ ?_ (mul_lt_mul_of_pos_left h Real.pi_pos)
  · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hu.1 Real.pi_pos.le],
      by nlinarith [mul_le_mul_of_nonneg_left hu.2 Real.pi_pos.le]⟩
  · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hv.1 Real.pi_pos.le],
      by nlinarith [mul_le_mul_of_nonneg_left hv.2 Real.pi_pos.le]⟩

private theorem expanding_real_test {r u : ℝ} (h₀ : 0≤r) (h₁ : r≤1)
    (hu : u ∈ Icc (-1/2:ℝ) (1/2)) :
    Real.sin (Real.pi*u)^2 ≤ r^2 ↔ u∈Icc (-halfAngleCut r) (halfAngleCut r) := by
  have hc := halfAngleCut_mem h₀
  have hp : halfAngleCut r∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith [hc.1],hc.2⟩
  have hm : -halfAngleCut r∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have hneg : Real.sin (Real.pi*(-halfAngleCut r))= -r := by
    rw [mul_neg,Real.sin_neg,sin_halfAngleCut h₀ h₁]
  have hpos := sin_halfAngleCut h₀ h₁
  rw [sq_le_sq,abs_of_nonneg h₀,abs_le]
  change _ ↔ -halfAngleCut r≤u ∧ u≤halfAngleCut r
  calc
    _ ↔ Real.sin (Real.pi*(-halfAngleCut r)) ≤ Real.sin (Real.pi*u) ∧
        Real.sin (Real.pi*u) ≤ Real.sin (Real.pi*halfAngleCut r) := by rw [hneg,hpos]
    _ ↔ _ := and_congr (sin_halfAngle_mono.le_iff_le hm hu) (sin_halfAngle_mono.le_iff_le hu hp)

private theorem contracting_real_test {r u : ℝ} (h₀ : 0≤r) (h₁ : r≤1)
    (hu : u∈Icc (0:ℝ) 1) :
    r^2 ≤ Real.sin (Real.pi*u)^2 ↔ u∈Icc (halfAngleCut r) (1-halfAngleCut r) := by
  have hs : 0≤Real.sin (Real.pi*u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hu.1) (by nlinarith [mul_le_mul_of_nonneg_left hu.2 Real.pi_pos.le])
  have hc := halfAngleCut_mem h₀
  have hp : halfAngleCut r∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith [hc.1],hc.2⟩
  have htest {v : ℝ} (hv : v∈Icc (-1/2:ℝ) (1/2)) :
      r ≤ Real.sin (Real.pi*v) ↔ halfAngleCut r≤v := by
    simpa only [sin_halfAngleCut h₀ h₁] using (sin_halfAngle_mono.le_iff_le hp hv)
  rw [sq_le_sq₀ h₀ hs]
  by_cases hm : u≤1/2
  · rw [htest (show u∈Icc (-1/2:ℝ) (1/2) from ⟨by linarith [hu.1],hm⟩)]
    simp only [mem_Icc]
    exact ⟨fun h => ⟨h,by linarith [hc.2]⟩,And.left⟩
  · have hu' : 1-u∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith [hu.2],by linarith⟩
    have he : Real.sin (Real.pi*u)=Real.sin (Real.pi*(1-u)) := by
      rw [show Real.pi*(1-u)=Real.pi-Real.pi*u by ring,Real.sin_pi_sub]
    rw [he,htest hu']
    simp only [mem_Icc]
    constructor <;> intro h
    · exact ⟨by linarith [hc.2],by linarith⟩
    · linarith [h.2]

private theorem representative_in_Icc (θ : UnitAddCircle) (a : ℝ) :
    ∃ u∈Icc a (a+1), (u:UnitAddCircle)=θ := by
  have h := AddCircle.coe_image_Icc_eq (p := (1:ℝ)) a
  change θ∈((↑) : ℝ → UnitAddCircle) '' Icc a (a+1)
  rw [h]
  exact mem_univ _

/-- The initial regions are literal images of closed intervals on the
projective circle. In particular the expanding interval wraps around
zero and the contracting interval is centered at one half. -/
theorem firstScale_arc_realization (b : ℝ) (hb : 1<b) :
    firstExpanding b = ((↑) : ℝ → UnitAddCircle) ''
      Icc (-(halfAngleCut ((b⁻¹)^3))) (halfAngleCut ((b⁻¹)^3)) ∧
    firstContracting b = ((↑) : ℝ → UnitAddCircle) ''
      Icc (halfAngleCut b⁻¹) (1-halfAngleCut b⁻¹) := by
  have hi : 0<b⁻¹ := inv_pos.mpr (by linarith)
  have hi₁ : b⁻¹≤1 := (inv_lt_one₀ (by linarith)).mpr hb |>.le
  have hr : (b⁻¹)^3≤1 := pow_le_one₀ hi.le hi₁
  have poweq : (b⁻¹)^6=((b⁻¹)^3)^2 := by ring
  constructor
  · ext θ
    constructor
    · intro hθ
      obtain ⟨u,hu,rfl⟩ := representative_in_Icc θ (-1/2)
      have hu' : u∈Icc (-1/2:ℝ) (1/2) := ⟨hu.1,by linarith [hu.2]⟩
      refine ⟨u,(expanding_real_test (pow_nonneg hi.le _) hr hu').mp ?_,rfl⟩
      simpa only [firstExpanding,mem_setOf_eq,verticalWeight_coe,poweq] using hθ
    · rintro ⟨u,hu,rfl⟩
      have hc := halfAngleCut_mem (pow_nonneg hi.le (n := 3))
      have hu' : u∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith [hu.1,hc.2],by linarith [hu.2,hc.2]⟩
      have he := (expanding_real_test (pow_nonneg hi.le _) hr hu').mpr hu
      simpa only [firstExpanding,mem_setOf_eq,verticalWeight_coe,poweq] using he
  · ext θ
    constructor
    · intro hθ
      obtain ⟨u,hu,rfl⟩ := representative_in_Icc θ 0
      have hu' : u∈Icc (0:ℝ) 1 := by simpa using hu
      refine ⟨u,(contracting_real_test hi.le hi₁ hu').mp ?_,rfl⟩
      simpa only [firstContracting,mem_setOf_eq,verticalWeight_coe] using hθ
    · rintro ⟨u,hu,rfl⟩
      have hc := halfAngleCut_mem hi.le
      have hu' : u∈Icc (0:ℝ) 1 := ⟨by linarith [hu.1,hc.1],by linarith [hu.2,hc.1]⟩
      have he := (contracting_real_test hi.le hi₁ hu').mpr hu
      simpa only [firstContracting,mem_setOf_eq,verticalWeight_coe] using he

#print axioms firstScale_arc_realization

end
end AutonomousStrange.BaseProjective
