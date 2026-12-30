import Witness.LanfordEntrySecant

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The two-point error for a quadratic Taylor jet retains the separation
factor. With entry scale r, the remainder is cubic in r even before the
two scaled times are required to be separated. -/
theorem scaled_quadratic_seed_secant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : ℝ → E) (hZ : ContDiff ℝ 3 Z) (hZero : deriv Z 0=0)
    (a : E) (ha : deriv (deriv Z) 0=a) :
    ∃ L≥0, ∀ r∈Icc (0:ℝ) 1, ∀ u∈Icc (-1:ℝ) 1, ∀ v∈Icc (-1:ℝ) 1,
      ‖Z (v*r)-Z (u*r)-(r^2*((v^2-u^2)/2)) • a‖ ≤
        L*r^3*(max |u| |v|)^2*|v-u| := by
  have hZ' : ContDiff ℝ 2 (deriv Z) :=
    ((contDiff_succ_iff_deriv (n:=2)).mp (by simpa using hZ)).2.2
  have hZ'' : ContDiff ℝ 1 (deriv (deriv Z)) :=
    ((contDiff_succ_iff_deriv (n:=1)).mp (by simpa using hZ')).2.2
  have hZ''' : Continuous (deriv (deriv (deriv Z))) :=
    contDiff_zero.mp (((contDiff_succ_iff_deriv (n:=0)).mp (by simpa using hZ'')).2.2)
  let I := Icc (-1:ℝ) 1
  obtain ⟨L,hL⟩ := (isCompact_Icc : IsCompact I).exists_bound_of_continuousOn hZ'''.continuousOn
  have h0I : (0:ℝ)∈I := by norm_num [I]
  have hL₀ : 0≤L := (norm_nonneg _).trans (hL 0 h0I)
  have hLin (x : ℝ) (hx : x∈I) : ‖deriv (deriv Z) x-a‖≤L*|x| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hZ''.differentiable (by norm_num) t) hL (convex_Icc (-1:ℝ) 1) h0I hx
    rwa [ha,sub_zero,Real.norm_eq_abs] at h
  let U := fun t : ℝ => deriv Z t-t • a
  have hU (t : ℝ) : HasDerivAt U (deriv (deriv Z) t-a) t := by
    have h := ((hZ'.differentiable (by norm_num) t).hasDerivAt).sub
      ((hasDerivAt_id t).smul_const a)
    simpa only [U,id_eq,one_smul] using h
  have hU0 : U 0=0 := by simp [U,hZero]
  let R := fun t : ℝ => Z t-(t^2/2) • a
  have hR (t : ℝ) : HasDerivAt R (U t) t := by
    have hs : HasDerivAt (fun t : ℝ => t^2/2) t t := by
      convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
      simp
    exact ((hZ.differentiable (by norm_num) t).hasDerivAt).sub (hs.smul_const a)
  have hBound (x : ℝ) (hx : x∈I) : ‖U x‖≤L*|x|^2 := by
    let J := Icc (-|x|) |x|
    have hJ : J⊆I := by
      intro s hs
      exact abs_le.mp ((abs_le.mpr hs).trans (abs_le.mpr hx))
    have h0J : (0:ℝ)∈J := abs_le.mp (by simp)
    have hxJ : x∈J := abs_le.mp le_rfl
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hU t).differentiableAt)
      (fun t ht => by
        rw [(hU t).deriv]
        exact (hLin t (hJ ht)).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hL₀))
      (convex_Icc (-|x|) |x|) h0J hxJ
    simpa only [hU0,sub_zero,Real.norm_eq_abs,pow_two,mul_assoc] using h
  refine ⟨L,hL₀,fun r hr u hu v hv => ?_⟩
  let H := max |u| |v|
  have hH : 0≤H := (abs_nonneg _).trans (le_max_left _ _)
  have hH₁ : H≤1 := max_le (abs_le.mpr hu) (abs_le.mpr hv)
  let J := Icc (-(r*H)) (r*H)
  have hJ : J⊆I := by
    intro s hs
    exact abs_le.mp ((abs_le.mpr hs).trans (mul_le_one₀ hr.2 hH hH₁))
  have hU' : u*r∈J := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg hr.1,mul_comm |u| r]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hr.1
  have hV' : v*r∈J := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg hr.1,mul_comm |v| r]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.1
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hR t).differentiableAt)
    (fun t ht => by
      rw [(hR t).deriv]
      exact (hBound t (hJ ht)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2) hL₀))
    (convex_Icc (-(r*H)) (r*H)) hU' hV'
  have he : R (v*r)-R (u*r)=Z (v*r)-Z (u*r)-(r^2*((v^2-u^2)/2)) • a := by
    dsimp only [R]
    rw [show r^2*((v^2-u^2)/2)=(v*r)^2/2-(u*r)^2/2 by ring, sub_smul]
    abel
  rw [he,Real.norm_eq_abs,show v*r-u*r=(v-u)*r by ring,abs_mul,abs_of_nonneg hr.1] at h
  exact h.trans_eq (by change L*(r*H)^2*(|v-u| * r)=L*r^3*H^2 * |v-u|; ring)

#print axioms scaled_quadratic_seed_secant

end
end FeigenbaumTangency
