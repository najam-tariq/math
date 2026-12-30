import NT.DynamicalSystems.InformationDimension.GridGeometry

open Set MeasureTheory Real
open scoped ENNReal

namespace FOY
noncomputable section

theorem ray_chord (y z : ℝ) : ‖ray y-ray z‖=2*|sin (π*(y-z))| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg _))).mp
  rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,sq_abs]
  simp only [ray,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have hc := cos_sub (2*π*y) (2*π*z)
  have hd := cos_two_mul (π*(y-z))
  rw [show 2*(π*(y-z))=2*π*y-2*π*z by ring] at hd
  nlinarith only [hc,hd,sin_sq_add_cos_sq (2*π*y),sin_sq_add_cos_sq (2*π*z),
    sin_sq_add_cos_sq (π*(y-z))]

theorem ray_inverse_lip {x u : ℝ} (hx : 0≤x) (hu : 0≤u) (y v : ℝ) :
    ‖ray y-ray v‖≤2*‖annularPoint x y-annularPoint u v‖ := by
  let A := annularPoint x y
  let B := annularPoint u v
  have hAlg : ((1+x:ℝ):ℂ)*(ray y-ray v) = A-B+((u-x:ℝ):ℂ)*ray v := by
    simp only [A,B,annularPoint,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sub]
    ring
  have h1 := norm_add_le (A-B) (((u-x:ℝ):ℂ)*ray v)
  rw [← hAlg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0≤1+x),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    ray_norm,mul_one] at h1
  have hdist := abs_norm_sub_norm_le B A
  change |‖annularPoint u v‖-‖annularPoint x y‖|≤‖B-A‖ at hdist
  rw [annular_norm hu,annular_norm hx,show (1+u)-(1+x)=u-x by ring,norm_sub_rev] at hdist
  have H : ‖ray y-ray v‖≤(1+x)*‖ray y-ray v‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  exact H.trans (h1.trans (by linarith only [hdist]))

theorem chord_jordan {u : ℝ} (hu : |u|≤1/2) : 2*|u|≤|sin (π*u)| := by
  have hpi := pi_pos
  have h : |π*u|≤π/2 := by
    rw [abs_mul,abs_of_pos hpi]
    linarith only [mul_le_mul_of_nonneg_left hu hpi.le]
  have H := mul_abs_le_abs_sin h
  rw [abs_mul,abs_of_pos hpi, ← mul_assoc,div_mul_cancel₀ _ hpi.ne'] at H
  exact H

theorem circle_near {y z : ℝ} (hy : y∈Ico (0:ℝ) 1) (hz : z∈Ico (0:ℝ) 1) :
    ∃ j∈({-1,0,1}:Finset ℤ), 4*|y-(z+j)|≤‖ray y-ray z‖ := by
  let t := y-z
  have hTL : -1<t := by dsimp [t]; linarith only [hy.1,hz.2]
  have hTR : t<1 := by dsimp [t]; linarith only [hy.2,hz.1]
  have H (j : ℤ) (hj : j∈({-1,0,1}:Finset ℤ))
      (h : |t-j|≤1/2) (hs : |sin (π*(t-j))|=|sin (π*t)|) :
      ∃ j∈({-1,0,1}:Finset ℤ), 4*|y-(z+j)|≤‖ray y-ray z‖ := by
    refine ⟨j,hj,?_⟩
    rw [ray_chord,show y-(z+j)=t-j by dsimp [t]; ring,← hs]
    linarith only [chord_jordan h]
  by_cases hleft : t < -(1/2)
  · apply H (-1) (by simp)
    · norm_num
      exact abs_le.mpr ⟨by linarith only [hTL],by linarith only [hleft]⟩
    · rw [Int.cast_neg,Int.cast_one,show π*(t-(-1:ℝ))=π*t+π by ring,sin_add_pi,abs_neg]
  · by_cases hright : 1/2 < t
    · apply H 1 (by simp)
      · exact abs_le.mpr ⟨by norm_num; linarith only [hright],by norm_num; linarith only [hTR]⟩
      · rw [Int.cast_one,show π*(t-1)=π*t-π by ring,sin_sub_pi,abs_neg]
    · apply H 0 (by simp)
      · rw [Int.cast_zero,sub_zero]
        exact abs_le.mpr ⟨le_of_not_gt hleft,le_of_not_gt hright⟩
      · simp

def angularFootprint (ε : ℝ) (j : ℤ×ℤ) : Set ℝ :=
  {y∈Ico (0:ℝ) 1 | ∃ x∈Icc (0:ℝ) 1, gridIndex ε (annularPoint x y)=j}

theorem angular_footprint_bound {ε : ℝ} (hε : 0<ε) (j : ℤ×ℤ) :
    volume (angularFootprint ε j) ≤ ENNReal.ofReal (3*Real.sqrt 2*ε) := by
  by_cases h : (angularFootprint ε j).Nonempty
  · obtain ⟨z,hz,⟨u,hu,huCell⟩⟩ := h
    let D := Real.sqrt 2*ε/2
    have hD : 0≤D := by dsimp [D]; positivity
    let B (v : ℝ) := Icc (v-D) (v+D)
    have hcov : angularFootprint ε j ⊆ (B (z-1) ∪ B z) ∪ B (z+1) := by
      rintro y ⟨hy,x,hx,hxCell⟩
      have hd := same_grid_diameter hε (hxCell.trans huCell.symm)
      have hray := (ray_inverse_lip hx.1 hu.1 y z).trans
        (mul_le_mul_of_nonneg_left hd (by norm_num))
      obtain ⟨k,hk,hDist⟩ := circle_near hy hz
      have habs : |y-(z+(k:ℝ))|≤D := by
        dsimp [D]
        linarith only [hDist.trans hray]
      have hb : y∈B (z+(k:ℝ)) := by
        obtain ⟨h₀,h₁⟩ := abs_le.mp habs
        exact ⟨by linarith only [h₀],by linarith only [h₁]⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with h|h|h <;> subst k
      · exact Or.inl (Or.inl (by simpa using hb))
      · exact Or.inl (Or.inr (by simpa using hb))
      · exact Or.inr (by simpa using hb)
    have hvol (v : ℝ) : volume (B v)=ENNReal.ofReal (2*D) := by
      rw [Real.volume_Icc,show v+D-(v-D)=2*D by ring]
    calc
      _ ≤ volume ((B (z-1) ∪ B z) ∪ B (z+1)) := measure_mono hcov
      _ ≤ volume (B (z-1))+volume (B z)+volume (B (z+1)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (le_refl _))
      _ = _ := by
        have h₂ : 0≤2*D := mul_nonneg (by norm_num) hD
        rw [hvol,hvol,hvol,← ENNReal.ofReal_add h₂ h₂,← ENNReal.ofReal_add (add_nonneg h₂ h₂) h₂]
        dsimp [D]
        ring_nf
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le

#print axioms angular_footprint_bound

end
end FOY
