import Witness.LanfordRealPerturbedComposition

namespace FeigenbaumTangency
open Set
noncomputable section

private theorem inv_secant_bound {a b D : ℝ}
    (ha : a≠0) (hb : b≠0)
    (hA : |a⁻¹|≤4) (hB : |b⁻¹|≤4) (hD : |a-b|≤D) :
    |a⁻¹-b⁻¹|≤16*D := by
  have h : a⁻¹-b⁻¹= -((a-b)*(a⁻¹*b⁻¹)) := by
    field_simp
    ring
  rw [h,abs_neg,abs_mul,abs_mul]
  exact (mul_le_mul hD (mul_le_mul hA hB (abs_nonneg _) (by norm_num))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans hD)).trans_eq (by ring)

/-- The reciprocal normalization preserves the mixed size/separation
bound after subtracting the tangent at the common base. -/
theorem finiteJet_normalize_two_input_bound {n : ℕ} {I : Set ℝ}
    {f g₁ g₂ p : ℝ → ℝ} {s d₁ d₂ E δ M A C : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg₁ : ContDiff ℝ shapeSmoothOrder g₁)
    (hg₂ : ContDiff ℝ shapeSmoothOrder g₂) (hp : ContDiff ℝ shapeSmoothOrder p)
    (hs : s≠0) (hs₁ : s+d₁≠0) (hs₂ : s+d₂≠0)
    (hB : |s⁻¹|≤4) (hB₁ : |(s+d₁)⁻¹|≤4) (hB₂ : |(s+d₂)⁻¹|≤4)
    (hδ : 0≤δ) (hE : 0≤E) (hM : 0≤M) (hA : 0≤A) (hC : 0≤C)
    (hd₁ : |d₁|≤E) (hd₂ : |d₂|≤E) (hd : |d₂-d₁|≤δ)
    (hBase : FiniteJetBound n f I M) (hNear : FiniteJetBound n (g₁-f) I (A*E))
    (hDiff : FiniteJetBound n (g₂-g₁) I (A*δ))
    (hR : FiniteJetBound n (fun x => g₂ x-g₁ x-p x) I (C*E*δ)) :
    FiniteJetBound n
      (fun x => g₂ x/(s+d₂)-g₁ x/(s+d₁)-(p x-(d₂-d₁)*(f x/s))/s)
      I ((4*C+32*A+128*M)*E*δ) := by
  let a := (s+d₂)⁻¹
  let b := (s+d₁)⁻¹
  let c := s⁻¹
  let r₁ := a-c
  let r₂ := a-b
  let r₃ := r₂+(d₂-d₁)*c^2
  have h1 : |b-c|≤16*E := inv_secant_bound hs₁ hs hB₁ hB (by simpa using hd₁)
  have h2 : |r₁|≤16*E := inv_secant_bound hs₂ hs hB₂ hB (by simpa using hd₂)
  have h12 : |r₂|≤16*δ := inv_secant_bound hs₂ hs₁ hB₂ hB₁ (by
    simpa only [add_sub_add_left_eq_sub] using hd)
  have hr : r₃=(d₂-d₁)*(c*(c-b)+b*(c-a)) := by
    dsimp [r₃,r₂,c,b,a]
    field_simp
    ring
  have h3 : |r₃|≤128*E*δ := by
    rw [hr,abs_mul]
    have h₁ : |c-b|≤16*E := (abs_sub_comm _ _).trans_le h1
    have h₂ : |c-a|≤16*E := (abs_sub_comm _ _).trans_le h2
    have hh : |c*(c-b)+b*(c-a)|≤128*E := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      have hu := mul_le_mul hB h₁ (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
      have hv := mul_le_mul hB₁ h₂ (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
      linarith only [hu,hv]
    exact (mul_le_mul hd hh (abs_nonneg _) hδ).trans_eq (by ring)
  have hX := (hR.const_mul_real c).weaken le_rfl
    (mul_le_mul_of_nonneg_right hB (by positivity))
  have hY := (hDiff.const_mul_real r₁).weaken le_rfl
    (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hZ := (hNear.const_mul_real r₂).weaken le_rfl
    (mul_le_mul_of_nonneg_right h12 (by positivity))
  have hW := (hBase.const_mul_real r₃).weaken le_rfl
    (mul_le_mul_of_nonneg_right h3 hM)
  have hXS : ContDiff ℝ shapeSmoothOrder (fun x => c*(g₂ x-g₁ x-p x)) :=
    contDiff_const.mul ((hg₂.sub hg₁).sub hp)
  have hYS : ContDiff ℝ shapeSmoothOrder (fun x => r₁*(g₂ x-g₁ x)) :=
    contDiff_const.mul (hg₂.sub hg₁)
  have hZS : ContDiff ℝ shapeSmoothOrder (fun x => r₂*(g₁ x-f x)) :=
    contDiff_const.mul (hg₁.sub hf)
  have hWS : ContDiff ℝ shapeSmoothOrder (fun x => r₃*f x) := contDiff_const.mul hf
  have h := FiniteJetBound.add ((hXS.add hYS).add hZS) hWS
    (FiniteJetBound.add (hXS.add hYS) hZS (FiniteJetBound.add hXS hYS hX hY) hZ) hW
  have he : (fun x => c*(g₂ x-g₁ x-p x)+r₁*(g₂ x-g₁ x)+r₂*(g₁ x-f x)+r₃*f x)=
      (fun x => g₂ x/(s+d₂)-g₁ x/(s+d₁)-(p x-(d₂-d₁)*(f x/s))/s) := by
    funext x
    dsimp only [r₁,r₂,r₃,c,b,a]
    ring
  rw [he] at h
  exact h.weaken le_rfl (le_of_eq (by ring))

#print axioms finiteJet_normalize_two_input_bound

end
end FeigenbaumTangency
