import NT.DynamicalSystems.InformationDimension.Rounding

open Set Real
open scoped Classical

namespace FOY
noncomputable section

/-- The fixed, half-open Euclidean square grid. The labels are based
on the actual real and imaginary coordinates, not cylinder labels. -/
def gridIndex (ε : ℝ) (z : ℂ) : ℤ × ℤ := (⌊z.re/ε⌋,⌊z.im/ε⌋)

theorem same_floor_close {ε x y : ℝ} (he : 0<ε) (h : ⌊x/ε⌋=⌊y/ε⌋) : |x-y|<ε := by
  have hx := Int.floor_le (x/ε)
  have hy := Int.floor_le (y/ε)
  have hx' := Int.lt_floor_add_one (x/ε)
  have hy' := Int.lt_floor_add_one (y/ε)
  rw [h] at hx hx'
  apply abs_lt.mpr
  constructor
  · have H : y/ε-x/ε<1 := by linarith only [hy',hx]
    rw [← sub_div,div_lt_one he] at H
    linarith only [H]
  · have H : x/ε-y/ε<1 := by linarith only [hx',hy]
    rwa [← sub_div,div_lt_one he] at H

theorem same_grid_diameter {ε : ℝ} (he : 0<ε) {z w : ℂ}
    (h : gridIndex ε z = gridIndex ε w) : ‖z-w‖≤Real.sqrt 2*ε := by
  have h₁ := (same_floor_close he (congrArg Prod.fst h)).le
  have h₂ := (same_floor_close he (congrArg Prod.snd h)).le
  have hu : (z.re-w.re)^2≤ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hv : (z.im-w.im)^2≤ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,mul_pow,
    Real.sq_sqrt (by norm_num)]
  nlinarith only [hu,hv]

theorem floor_difference (x y : ℝ) :
    |(⌊x⌋:ℝ)-(⌊y⌋:ℝ)| ≤ |x-y|+2 := by
  calc
    _ = |((⌊x⌋:ℝ)-x)+(x-y)+(y-(⌊y⌋:ℝ))| := by congr 1; ring
    _ ≤ |((⌊x⌋:ℝ)-x)+(x-y)|+|y-(⌊y⌋:ℝ)| := abs_add_le _ _
    _ ≤ _ := by
      have h := abs_add_le ((⌊x⌋:ℝ)-x) (x-y)
      have hx := floor_error x
      have hy := floor_error y
      rw [abs_sub_comm] at hy
      linarith only [h,hx,hy]

def indexFrame (M : ℤ) : Finset (ℤ×ℤ) :=
  (Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M)

/-- A set of diameter at most K grid widths meets a bounded number
of cells. This is a bound on the actual Euclidean grid labels. -/
theorem bounded_hits (K : ℝ) :
    ∃ D : ℕ, ∀ ε>0, ∀ S : Set ℂ,
      (∀ z∈S, ∀ w∈S, ‖z-w‖ ≤ K*ε) →
      ∃ T : Finset (ℤ×ℤ), (gridIndex ε '' S) ⊆ (T : Set (ℤ×ℤ)) ∧ T.card≤D := by
  let M : ℤ := ⌈K+2⌉
  let frame := indexFrame M
  refine ⟨frame.card,fun ε he S hS => ?_⟩
  by_cases h : S.Nonempty
  · obtain ⟨w,hw⟩ := h
    let b := gridIndex ε w
    let T := frame.image (fun p => (p.1+b.1,p.2+b.2))
    refine ⟨T,?_ ,Finset.card_image_le⟩
    rintro _ ⟨z,hz,rfl⟩
    have hzn := hS z hz w hw
    have hre := (Complex.abs_re_le_norm (z-w)).trans hzn
    have him := (Complex.abs_im_le_norm (z-w)).trans hzn
    rw [Complex.sub_re] at hre
    rw [Complex.sub_im] at him
    have hf (x y : ℝ) (hu : |x-y|≤K*ε) :
        -M≤⌊x/ε⌋-⌊y/ε⌋ ∧ ⌊x/ε⌋-⌊y/ε⌋≤M := by
      have hh := floor_difference (x/ε) (y/ε)
      rw [← sub_div,abs_div,abs_of_pos he] at hh
      have hl := (div_le_iff₀ he).mpr hu
      have hup : |((⌊x/ε⌋:ℝ)-(⌊y/ε⌋:ℝ))| ≤ (M:ℝ) :=
        hh.trans ((add_le_add hl (le_refl (2:ℝ))).trans (Int.le_ceil (K+2)))
      obtain ⟨h₀,h₁⟩ := abs_le.mp hup
      exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩
    have hRe := hf _ _ hre
    have hIm := hf _ _ him
    apply Finset.mem_image.mpr
    refine ⟨(⌊z.re/ε⌋-⌊w.re/ε⌋,⌊z.im/ε⌋-⌊w.im/ε⌋),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hRe,Finset.mem_Icc.mpr hIm⟩
    · simp [gridIndex,b]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅,by simp,by simp⟩

def ray (y : ℝ) : ℂ := Complex.exp (((2*π*y:ℝ):ℂ)*Complex.I)
def annularPoint (x y : ℝ) : ℂ := ((1+x:ℝ):ℂ)*ray y

theorem ray_norm (y : ℝ) : ‖ray y‖=1 := by
  simp [ray,Complex.norm_exp,Complex.mul_re]

theorem ray_lipschitz (y z : ℝ) : ‖ray y-ray z‖≤4*π*|y-z| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [ray,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have h1 := abs_cos_sub_cos_le (2*π*y) (2*π*z)
  have h2 := abs_sin_sub_sin_le (2*π*y) (2*π*z)
  have he : |2*π*y-2*π*z|=2*π*|y-z| := by
    rw [show 2*π*y-2*π*z=(2*π)*(y-z) by ring,abs_mul,abs_of_pos (by positivity)]
  rw [he] at h1 h2
  linarith only [h1,h2]

theorem annular_norm {x y : ℝ} (hx : 0≤x) : ‖annularPoint x y‖=1+x := by
  rw [annularPoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),
    ray_norm,mul_one]

theorem radial_gap_avoids_cell {ε x y u v : ℝ} (hε : 0<ε) (hx : 0≤x) (hu : 0≤u)
    (hgap : Real.sqrt 2*ε < |x-u|) :
    gridIndex ε (annularPoint x y) ≠ gridIndex ε (annularPoint u v) := by
  intro h
  have hn := abs_norm_sub_norm_le (annularPoint x y) (annularPoint u v)
  rw [annular_norm hx,annular_norm hu,show (1+x)-(1+u)=x-u by ring] at hn
  exact (not_le_of_gt hgap) (hn.trans (same_grid_diameter hε h))

theorem annular_diameter {x x' : ℝ} (hx' : x'∈Icc (0:ℝ) 1) (y y' : ℝ) :
    ‖annularPoint x y-annularPoint x' y'‖≤|x-x'|+8*π*|y-y'| := by
  have hAlg : annularPoint x y-annularPoint x' y' =
      ((x-x':ℝ):ℂ)*ray y+((1+x':ℝ):ℂ)*(ray y-ray y') := by
    simp only [annularPoint,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sub]
    ring
  rw [hAlg]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,ray_norm,mul_one,
    abs_of_nonneg (by linarith only [hx'.1] : 0≤1+x')]
  have h1 := mul_le_mul (show 1+x'≤2 by linarith only [hx'.2])
    (ray_lipschitz y y') (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  linarith only [h1]

#print axioms same_grid_diameter
#print axioms bounded_hits
#print axioms radial_gap_avoids_cell
#print axioms annular_diameter

end
end FOY
