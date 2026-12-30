import Witness.LanfordDepth32RealWindow

namespace FeigenbaumTangency
open Set
noncomputable section

/-- A weak comparison of two actual real returns. Only the reference
map requires Lipschitz information, and the inner and outer evaluations
use different bounds. The resulting factor is below the square of
the certified expanding eigenvalue. -/
theorem normalizedRealReturn_weak_comparison {F G : ℝ→ℝ} {δ : ℝ}
    (hF : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hG : MapsTo G (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hFscale : (39:ℝ)/100≤|F 1|) (hFupper : |F 1|≤(41:ℝ)/100)
    (hGupper : |G 1|≤(41:ℝ)/100) (hGne : G 1≠0)
    (hNear : ∀ y∈Icc (-1:ℝ) 1, |F y-G y|≤δ)
    (hInner : ∀ y z : ℝ, |y|≤(41:ℝ)/100 → |z|≤(41:ℝ)/100 →
      |G y-G z|≤((13:ℝ)/10)*|y-z|)
    (hOuter : ∀ y∈Icc (-1:ℝ) 1, ∀ z∈Icc (-1:ℝ) 1, |G y-G z|≤((13:ℝ)/5)*|y-z|)
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) (hRG : |normalizedRealReturn G x|≤1) :
    |normalizedRealReturn F x-normalizedRealReturn G x|≤21*δ := by
  let a := F 1
  let b := G 1
  let u := a*x
  let v := b*x
  let y := F u
  let z := G v
  have hd : |a-b|≤δ := hNear 1 (by norm_num)
  have hd0 : 0≤δ := (abs_nonneg _).trans hd
  have hu : |u|≤(41:ℝ)/100 := by
    dsimp only [u]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hFupper
  have hv : |v|≤(41:ℝ)/100 := by
    dsimp only [v]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hGupper
  have huI := abs_le.mp (hu.trans (by norm_num : (41:ℝ)/100≤1))
  have hvI := abs_le.mp (hv.trans (by norm_num : (41:ℝ)/100≤1))
  have hDiff : |u-v|≤δ := by
    dsimp only [u,v]
    rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hd
  have hYZ : |y-z|≤((23:ℝ)/10)*δ := by
    have ht := abs_sub_le (F u) (G u) (G v)
    have hg := (hInner u v hu hv).trans (mul_le_mul_of_nonneg_left hDiff (by norm_num))
    exact ht.trans (by linarith only [hNear u huI,hg])
  have hyI : y∈Icc (-1:ℝ) 1 := hF huI
  have hzI : z∈Icc (-1:ℝ) 1 := hG hvI
  have hN : |F y-G z|≤((349:ℝ)/50)*δ := by
    have ht := abs_sub_le (F y) (G y) (G z)
    have hg := (hOuter y hyI z hzI).trans (mul_le_mul_of_nonneg_left hYZ (by norm_num))
    exact ht.trans (by linarith only [hNear y hyI,hg])
  have hapos : 0 < |a| := (by norm_num : (0:ℝ)<39/100).trans_le hFscale
  have haNe : a≠0 := abs_pos.mp hapos
  have hbNe : b≠0 := hGne
  have hEq : normalizedRealReturn F x-normalizedRealReturn G x=
      ((F y-G z)-(a-b)*normalizedRealReturn G x)/a := by
    change F y/a-G z/b=((F y-G z)-(a-b)*(G z/b))/a
    field_simp [haNe,hbNe]
    ring
  rw [hEq,abs_div]
  apply (div_le_iff₀ hapos).2
  have hP : |(a-b)*normalizedRealReturn G x|≤δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hRG).trans hd
  have hh := abs_sub (F y-G z) ((a-b)*normalizedRealReturn G x)
  have hm := mul_le_mul_of_nonneg_left hFscale (by positivity : (0:ℝ)≤21*δ)
  linarith only [hh,hN,hP,hm,hd0]

#print axioms normalizedRealReturn_weak_comparison

end
end FeigenbaumTangency
