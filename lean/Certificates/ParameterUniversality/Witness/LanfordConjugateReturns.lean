import Witness.LanfordRealDeepNormalization

namespace FeigenbaumTangency
open Set Function
noncomputable section

def realOddConjugate (J : ℝ≃ℝ) (F : ℝ→ℝ) (x : ℝ) : ℝ := J (F (J.symm x))

private theorem realOddConjugate_semiconj (J : ℝ≃ℝ) (F : ℝ→ℝ) :
    Semiconj J F (realOddConjugate J F) := by
  intro x
  rw [realOddConjugate,J.symm_apply_apply]

def rescaledRealConjugacy (J : ℝ≃ℝ) (r : ℝ) (hr : r≠0) (hJr : J r≠0) : ℝ≃ℝ where
  toFun x := J (r*x)/J r
  invFun x := J.symm (J r*x)/r
  left_inv := fun x => by
    have hh : J r*(J (r*x)/J r)=J (r*x) := by field_simp
    change J.symm (J r*(J (r*x)/J r))/r=x
    rw [hh,J.symm_apply_apply]
    field_simp
  right_inv := fun x => by
    have hh : r*(J.symm (J r*x)/r)=J.symm (J r*x) := by field_simp
    change J (r*(J.symm (J r*x)/r))/J r=x
    rw [hh,J.apply_symm_apply]
    field_simp

theorem rescaledRealConjugacy_abs_le_one_iff (J : ℝ≃ℝ) (hm : StrictMono J)
    (h0 : J 0=0) (hOdd : ∀ x : ℝ, J (-x)= -J x)
    {r : ℝ} (hr : r≠0) (hJr : J r≠0) (x : ℝ) :
    |rescaledRealConjugacy J r hr hJr x|≤1 ↔ |x|≤1 := by
  have hAbs (x : ℝ) : |J x|=J |x| := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h,abs_of_nonneg (h0 ▸ hm.monotone h)]
    · have h' : J x<0 := h0 ▸ hm (lt_of_not_ge h)
      rw [abs_of_neg h',abs_of_neg (lt_of_not_ge h),hOdd]
  change |J (r*x)/J r|≤1 ↔ _
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hJr),one_mul,hAbs,hAbs,hm.le_iff_le,abs_mul]
  constructor
  · intro h
    apply (mul_le_mul_iff_of_pos_left (abs_pos.mpr hr)).mp
    simpa only [mul_one] using h
  · intro h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (abs_nonneg r)

/-- The doubled return rescales the conjugating coordinate
at exactly the critical orbit scale of the fixed map. -/
theorem normalizedRealReturn_iterate_conjugate
    {F : ℝ→ℝ} (hF0 : F 0=1) {s : ℝ} (hs : s≠0)
    (hFixed : ∀ (n : ℕ) (x : ℝ), |x|≤1 → (F^[2^n]) (s^n*x)=s^n*F x)
    (J : ℝ≃ℝ) (hm : StrictMono J) (h0 : J 0=0) (h1 : J 1=1)
    (hOdd : ∀ x : ℝ, J (-x)= -J x) (n : ℕ) :
    ∃ (K : ℝ≃ℝ), (∀ x, K x=J (s^n*x)/J (s^n)) ∧
      (∀ x, |K x|≤1 ↔ |x|≤1) ∧
      EqOn ((normalizedRealReturn^[n]) (realOddConjugate J F)) (realOddConjugate K F) (Icc (-1) 1) := by
  let G := realOddConjugate J F
  let r := s^n
  have hr : r≠0 := pow_ne_zero n hs
  have hJr : J r≠0 := fun h => hr (J.injective (h.trans h0.symm))
  let K := rescaledRealConjugacy J r hr hJr
  have hK (x : ℝ) : K x=J (r*x)/J r := rfl
  have hKabs := rescaledRealConjugacy_abs_le_one_iff J hm h0 hOdd hr hJr
  have hG0 : G 0=1 := by
    change J (F (J.symm 0))=1
    rw [←h0,J.symm_apply_apply,hF0,h1]
  have hScaleF : realReturnScale F n=r := by
    have h := hFixed n 0 (by norm_num)
    rw [mul_zero,hF0,mul_one] at h
    exact h
  have hInter := (realOddConjugate_semiconj J F).iterate_right (2^n)
  have hScaleG : realReturnScale G n=J r := by
    change (G^[2^n]) 0=J r
    rw [←h0,←hInter 0,show (F^[2^n]) 0=r from hScaleF]
  refine ⟨K,hK,hKabs,?_⟩
  intro x hx
  let y := K.symm x
  have hy : K y=x := K.apply_symm_apply x
  have hyB : |y|≤1 := (hKabs y).mp (hy.symm ▸ abs_le.mpr hx)
  have hI : J r*x=J (r*y) := by
    rw [←hy,hK]
    field_simp
  have hn : realReturnScale G n≠0 := hScaleG.symm ▸ hJr
  change ((normalizedRealReturn^[n]) G) x=K (F y)
  rw [normalizedRealReturn_iterate_scale hG0 hn]
  change (G^[2^n]) (realReturnScale G n*x)/realReturnScale G n=K (F y)
  rw [hScaleG,hI,←hInter (r*y),show (F^[2^n]) (r*y)=r*F y from hFixed n y hyB,hK]

theorem LanfordBranchSetup.normalized_conjugate_returns
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1) 1, F (F (-a*x))= -a*F x)
    (J : ℝ≃ℝ) (hm : StrictMono J) (h0 : J 0=0) (h1 : J 1=1)
    (hOdd : ∀ x : ℝ, J (-x)= -J x) (n : ℕ) :
    ∃ (K : ℝ≃ℝ), (∀ x, K x=J ((-a)^n*x)/J ((-a)^n)) ∧
      (∀ x, |K x|≤1 ↔ |x|≤1) ∧
      EqOn ((normalizedRealReturn^[n]) (realOddConjugate J F)) (realOddConjugate K F) (Icc (-1) 1) := by
  let S := fun x : ℝ => -a*x
  have hS : MapsTo S (Icc (-1:ℝ) 1) (Icc (-1) 1) := by
    intro x hx
    apply abs_le.mp
    change |-a*x|≤1
    rw [abs_mul,abs_neg,abs_of_pos B.branch.scale_pos]
    exact (mul_le_of_le_one_right B.branch.scale_pos.le (abs_le.mpr hx)).trans B.branch.scale_lt_one.le
  have hF : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
    intro x hx
    have h := B.chart.old_mapsTo hx
    exact ⟨by linarith only [h.1,B.branch.scale_lt_one],h.2⟩
  have hs := scaled_return_identity hF hS hFixed
  apply normalizedRealReturn_iterate_conjugate B.branch.critical_value
    (neg_ne_zero.mpr B.branch.scale_pos.ne') _ J hm h0 h1 hOdd n
  intro m x hx
  have h := hs m x (abs_le.mp hx)
  change (F^[2^m]) ((S^[m]) x)=(S^[m]) (F x) at h
  rwa [scaled_point_iterate,scaled_point_iterate] at h

#print axioms normalizedRealReturn_iterate_conjugate
#print axioms LanfordBranchSetup.normalized_conjugate_returns

end
end FeigenbaumTangency
