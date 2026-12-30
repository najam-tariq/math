import Witness.LanfordSuffixTimeBounds

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- One renormalization on a checked window. Retain one further spatial
derivative of both the map and the time velocity. No bound on a third
time derivative is required. -/
theorem higher_suffix_jets {b M : ℝ} (hb : 0<b) (hM : 1≤M) :
    ∃ C≥1, ∀ (G v : ℝ→ℝ), ContDiff ℝ shapeSmoothOrder G → ContDiff ℝ shapeSmoothOrder v →
      b≤|G 1| →
      MapsTo (fun x => G 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) →
      MapsTo (fun x => G (G 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) →
      FiniteJetBound 3 G (Icc (-1:ℝ) 1) M → FiniteJetBound 2 v (Icc (-1:ℝ) 1) M →
      FiniteJetBound 3 (normalizedRealReturn G) (Icc (-1:ℝ) 1) C ∧
      FiniteJetBound 2 (normalizedRealReturnTangent G v) (Icc (-1:ℝ) 1) C := by
  let S := b⁻¹*(6*(6*M)^3*M)
  let T := b⁻¹*((8*M^3+4*(8*M^3)*(2*M))+M*(256*M^4+b⁻¹*(8*M^3)))
  have hM₀ := zero_le_one.trans hM
  refine ⟨max 1 (max S T),le_max_left _ _,?_⟩
  intro G v hG hv hs hU hV hJ hj
  let I := Icc (-1:ℝ) 1
  let s := G 1
  let U := fun x : ℝ => s*x
  let V := G ∘ U
  let A := deriv G ∘ V
  let B := deriv G ∘ U
  let P := fun x => A x*B x*x
  let Q := fun x => P x-normalizedRealReturn G x
  have h1 : (1:ℝ)∈I := by norm_num [I]
  have hs₁ : |s|≤1 := abs_le.mpr (by simpa only [U,s,mul_one] using hU h1)
  have hsInv : |s⁻¹|≤b⁻¹ := by rw [abs_inv]; exact inv_anti₀ hb hs
  have hu : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hw := hG.comp hu
  have hd := (contDiff_infty_iff_deriv.mp hG).2
  have hA := hd.comp hw
  have hB := hd.comp hu
  have hR : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn G) := (hG.comp hw).div_const _
  have hP : ContDiff ℝ shapeSmoothOrder P := (hA.mul hB).mul contDiff_id
  have hQ : ContDiff ℝ shapeSmoothOrder Q := hP.sub hR
  have ju : FiniteJetBound 3 U I 1 := finiteJet_bound_scaled_id.weaken le_rfl hs₁
  constructor
  · have jv : FiniteJetBound 3 V I (6*M) := by
      convert FiniteJetBound.comp_fixed hG hu hU hM₀ le_rfl hJ ju using 1
      norm_num [Nat.factorial]
    have jW : FiniteJetBound 3 (G ∘ V) I (6*(6*M)^3*M) := by
      convert FiniteJetBound.comp_fixed hG hw hV hM₀ (by linarith only [hM]) hJ jv using 1
    have h := (jW.const_mul_real s⁻¹).weaken le_rfl
      (mul_le_mul_of_nonneg_right hsInv (by positivity))
    apply FiniteJetBound.weaken (A:=S) _ le_rfl ((le_max_left _ _).trans (le_max_right _ _))
    convert h using 1
    funext x
    change G (G (s*x))/s=s⁻¹*G (G (s*x))
    rw [div_eq_mul_inv,mul_comm]
  · have ju₂ := ju.weaken (by decide : 2≤3) le_rfl
    have jG := hJ.weaken (by decide : 2≤3) le_rfl
    have comp (F : ℝ→ℝ) (hF : ContDiff ℝ shapeSmoothOrder F) (jf : FiniteJetBound 2 F I M) :
        FiniteJetBound 2 (F ∘ U) I (2*M) := by
      convert FiniteJetBound.comp_fixed hF hu hU hM₀ le_rfl jf ju₂ using 1
      norm_num
    have jv := comp G hG jG
    have comp' (F : ℝ→ℝ) (hF : ContDiff ℝ shapeSmoothOrder F) (jf : FiniteJetBound 2 F I M) :
        FiniteJetBound 2 (F ∘ V) I (8*M^3) := by
      convert FiniteJetBound.comp_fixed hF hw hV hM₀ (by linarith only [hM]) jf jv using 1
      norm_num
      ring
    have jA := comp' _ hd hJ.derivative
    have jB := comp _ hd hJ.derivative
    have ji : FiniteJetBound 2 (id : ℝ→ℝ) I 1 := by
      simpa only [one_mul,id_eq,abs_one] using (finiteJet_bound_scaled_id (m:=2) (c:=(1:ℝ)))
    have jP : FiniteJetBound 2 P I (256*M^4) := by
      have hh := (FiniteJetBound.mul hA hB (by positivity) (by positivity) jA jB).mul
        (hA.mul hB) (show ContDiff ℝ shapeSmoothOrder (id : ℝ→ℝ) from contDiff_id)
        (by positivity) zero_le_one ji
      convert hh using 1
      ring
    have jR := normalizedRealReturn_uniform_spatial_two hG hb hM hs hU hV jG
    have jQ := jP.sub hP hR jR
    have jAh := FiniteJetBound.mul hA (hv.comp hu) (by positivity) (by positivity) jA (comp _ hv hj)
    have hh1 : |v 1|≤M := by simpa only [iteratedDeriv_zero] using hj 0 (by decide) 1 h1
    have jhQ := (jQ.const_mul_real (v 1)).weaken le_rfl
      (mul_le_mul_of_nonneg_right hh1 (by positivity))
    have hsum := FiniteJetBound.add (hv.comp hw) (hA.mul (hv.comp hu)) (comp' _ hv hj) jAh
    have jTot := FiniteJetBound.add ((hv.comp hw).add (hA.mul (hv.comp hu)))
      (contDiff_const.mul hQ) hsum jhQ
    have hh := (jTot.const_mul_real s⁻¹).weaken le_rfl
      (mul_le_mul_of_nonneg_right hsInv (by positivity))
    have hFormula : normalizedRealReturnTangent G v =
        fun x => s⁻¹*((v (V x)+A x*v (U x))+v 1*Q x) := by
      funext x
      rw [normalizedRealReturnTangent_apply]
      dsimp only [Q,P,A,B,V,U,Function.comp_apply,s]
      rw [div_eq_mul_inv,mul_comm]
    rw [hFormula]
    apply FiniteJetBound.weaken (A:=T) _ le_rfl ((le_max_right _ _).trans (le_max_right _ _))
    convert hh using 1
    unfold T
    ring

#print axioms higher_suffix_jets
end
end FeigenbaumTangency
