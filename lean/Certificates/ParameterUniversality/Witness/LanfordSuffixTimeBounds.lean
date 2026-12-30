import Witness.LanfordReturnTimeHessian
import Witness.LanfordRealPerturbedComposition

namespace FeigenbaumTangency
open Set Function
noncomputable section

private theorem old_interval_id_jet (n : ℕ) :
    FiniteJetBound n (id : ℝ→ℝ) (Icc (-1:ℝ) 1) 1 := by
  simpa only [one_mul,id_eq,abs_one] using (finiteJet_bound_scaled_id (m:=n) (c:=(1:ℝ)))

/-- Uniform spatial second jets of the normalized real return on any
fixed denominator window with certified inner domains. -/
theorem normalizedRealReturn_uniform_spatial_two {G : ℝ→ℝ} {b M : ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G) (hb : 0<b) (hM : 1≤M)
    (hs : b≤|G 1|)
    (hU : MapsTo (fun x => G 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => G (G 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hJ : FiniteJetBound 2 G (Icc (-1:ℝ) 1) M) :
    FiniteJetBound 2 (normalizedRealReturn G) (Icc (-1:ℝ) 1) (b⁻¹*(8*M^3)) := by
  let I := Icc (-1:ℝ) 1
  let s := G 1
  let U := fun x : ℝ => s*x
  let V := G ∘ U
  have h1 : (1:ℝ)∈I := by norm_num [I]
  have hs₁ : |s|≤1 := abs_le.mpr (by simpa only [U,s,mul_one] using hU h1)
  have hsInv : |s⁻¹|≤b⁻¹ := by rw [abs_inv]; exact inv_anti₀ hb hs
  have hU' : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV' : ContDiff ℝ shapeSmoothOrder V := hG.comp hU'
  have ju : FiniteJetBound 2 U I 1 := finiteJet_bound_scaled_id.weaken le_rfl hs₁
  have hM₀ : 0≤M := zero_le_one.trans hM
  have jv : FiniteJetBound 2 V I (2*M) := by
    convert FiniteJetBound.comp_fixed hG hU' hU hM₀ le_rfl hJ ju using 1
    norm_num
  have jw : FiniteJetBound 2 (G ∘ V) I (8*M^3) := by
    convert FiniteJetBound.comp_fixed hG hV' hV hM₀ (by linarith only [hM]) hJ jv using 1
    norm_num
    ring
  have hh := (jw.const_mul_real s⁻¹).weaken le_rfl (mul_le_mul_of_nonneg_right hsInv (by positivity))
  convert hh using 1
  funext x
  change G (G (s*x))/s=s⁻¹*G (G (s*x))
  rw [div_eq_mul_inv,mul_comm]

/-- Uniform first spatial jets of the tangent need only a second
spatial jet of the map. No higher spatial time derivative is used. -/
theorem normalizedRealReturnTangent_uniform_spatial_one {G h : ℝ→ℝ} {b M N : ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G) (hh : ContDiff ℝ shapeSmoothOrder h)
    (hb : 0<b) (hM : 1≤M) (hN : 0≤N) (hs : b≤|G 1|)
    (hU : MapsTo (fun x => G 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => G (G 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hJ : FiniteJetBound 2 G (Icc (-1:ℝ) 1) M) (hJ₁ : FiniteJetBound 1 h (Icc (-1:ℝ) 1) N) :
    FiniteJetBound 1 (normalizedRealReturnTangent G h) (Icc (-1:ℝ) 1)
      ((b⁻¹*(M+2*M^2+(4*M^3+b⁻¹*M^2)))*N) := by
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
  have hU' : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV' := hG.comp hU'
  have hd := (contDiff_infty_iff_deriv.mp hG).2
  have hA := hd.comp hV'
  have hB := hd.comp hU'
  have hR : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn G) := (hG.comp hV').div_const _
  have hP : ContDiff ℝ shapeSmoothOrder P := (hA.mul hB).mul contDiff_id
  have hQ : ContDiff ℝ shapeSmoothOrder Q := hP.sub hR
  have hM₀ : 0≤M := zero_le_one.trans hM
  have ju : FiniteJetBound 1 U I 1 := finiteJet_bound_scaled_id.weaken le_rfl hs₁
  have jv : FiniteJetBound 1 V I M := by
    simpa only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul] using
      FiniteJetBound.comp_fixed hG hU' hU hM₀ le_rfl (hJ.weaken (by decide : 1≤2) le_rfl) ju
  have jA : FiniteJetBound 1 A I (M^2) := by
    convert FiniteJetBound.comp_fixed hd hV' hV hM₀ hM hJ.derivative jv using 1
    norm_num [pow_two]
  have jB : FiniteJetBound 1 B I M := by
    simpa only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul] using
      FiniteJetBound.comp_fixed hd hU' hU hM₀ le_rfl hJ.derivative ju
  have jP : FiniteJetBound 1 P I (4*M^3) := by
    have h := (FiniteJetBound.mul hA hB (sq_nonneg M) hM₀ jA jB).mul
      (hA.mul hB) (show ContDiff ℝ shapeSmoothOrder (id : ℝ→ℝ) from contDiff_id)
      (by positivity) zero_le_one (old_interval_id_jet 1)
    convert h using 1
    norm_num
    ring
  have jR : FiniteJetBound 1 (normalizedRealReturn G) I (b⁻¹*M^2) := by
    have jW : FiniteJetBound 1 (G ∘ V) I (M^2) := by
      convert FiniteJetBound.comp_fixed hG hV' hV hM₀ hM (hJ.weaken (by decide : 1≤2) le_rfl) jv using 1
      norm_num [pow_two]
    have h := (jW.const_mul_real s⁻¹).weaken le_rfl (mul_le_mul_of_nonneg_right hsInv (sq_nonneg _))
    convert h using 1
    funext x
    change G (G (s*x))/s=s⁻¹*G (G (s*x))
    rw [div_eq_mul_inv,mul_comm]
  have jQ : FiniteJetBound 1 Q I (4*M^3+b⁻¹*M^2) := jP.sub hP hR jR
  have jhU : FiniteJetBound 1 (h ∘ U) I N := by
    simpa only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul] using
      FiniteJetBound.comp_fixed hh hU' hU hN le_rfl hJ₁ ju
  have jhV : FiniteJetBound 1 (h ∘ V) I (M*N) := by
    simpa only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul] using
      FiniteJetBound.comp_fixed hh hV' hV hN hM hJ₁ jv
  have jAh := FiniteJetBound.mul hA (hh.comp hU') (sq_nonneg M) hN jA jhU
  have hh1 : |h 1|≤N := by simpa only [iteratedDeriv_zero] using hJ₁ 0 (by decide) 1 h1
  have jhQ := (jQ.const_mul_real (h 1)).weaken le_rfl
    (mul_le_mul_of_nonneg_right hh1 (by positivity))
  have hsum := FiniteJetBound.add (hh.comp hV') (hA.mul (hh.comp hU')) jhV jAh
  have jTot := FiniteJetBound.add ((hh.comp hV').add (hA.mul (hh.comp hU')))
    (contDiff_const.mul hQ) hsum jhQ
  have hh₀ := (jTot.const_mul_real s⁻¹).weaken le_rfl
    (mul_le_mul_of_nonneg_right hsInv (by positivity))
  have hFormula : normalizedRealReturnTangent G h =
      fun x => s⁻¹*((h (V x)+A x*h (U x))+h 1*Q x) := by
    funext x
    rw [normalizedRealReturnTangent_apply]
    dsimp only [Q,P,A,B,V,U,Function.comp_apply,s]
    rw [div_eq_mul_inv,mul_comm]
  rw [hFormula]
  convert hh₀ using 1
  ring

#print axioms normalizedRealReturn_uniform_spatial_two
#print axioms normalizedRealReturnTangent_uniform_spatial_one

/-- Uniform acceleration forcing for a general safe real return:
neither the fixed-map numerical derivative bound nor a large denominator
is required, only a positive margin on the denominator. -/
theorem normalizedRealReturnCurvature_uniform_weak {G h : ℝ→ℝ} {b M N : ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G) (hh : ContDiff ℝ shapeSmoothOrder h)
    (hb : 0<b) (hM : 1≤M) (hN : 0≤N) (hs : b≤|G 1|)
    (hU : MapsTo (fun x => G 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => G (G 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hJ : FiniteJetBound 2 G (Icc (-1:ℝ) 1) M) (hJ₁ : FiniteJetBound 1 h (Icc (-1:ℝ) 1) N) :
    let T := b⁻¹*(M+2*M^2+(4*M^3+b⁻¹*M^2))
    let K := b⁻¹*(2*(1+M)+M*(1+M)^2+M*(2+M)+2*T)
    FiniteJetBound 0 (normalizedRealReturnCurvature G h) (Icc (-1:ℝ) 1) (K*N^2) := by
  intro T K j hj x hx
  rw [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero]
  let I := Icc (-1:ℝ) 1
  let u := G 1*x
  let v := G u
  let p := h 1*x
  let q := h u+deriv G u*p
  let z := 2*deriv h u*p+deriv (deriv G) u*p^2
  have hu : u∈I := hU hx
  have hv : v∈I := hV hx
  have hM₀ : 0≤M := zero_le_one.trans hM
  have hd : 0 < |G 1| := hb.trans_le hs
  have h1 : (1:ℝ)∈I := by norm_num [I]
  have hGd {x : ℝ} (hx : x∈I) : |deriv G x|≤M := by
    simpa only [iteratedDeriv_one] using hJ 1 (by decide) x hx
  have hGdd {x : ℝ} (hx : x∈I) : |deriv (deriv G) x|≤M := by
    simpa only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] using hJ 2 le_rfl x hx
  have hVal {x : ℝ} (hx : x∈I) : |h x|≤N := by
    simpa only [iteratedDeriv_zero] using hJ₁ 0 (by decide) x hx
  have hD {x : ℝ} (hx : x∈I) : |deriv h x|≤N := by simpa only [iteratedDeriv_one] using hJ₁ 1 le_rfl x hx
  have hp : |p|≤N := by
    change |h 1*x|≤N
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans (hVal h1)
  have hq : |q|≤(1+M)*N := by
    change |h u+deriv G u*p|≤_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (hVal hu) (mul_le_mul (hGd hu) hp (abs_nonneg _) hM₀)).trans_eq (by ring)
  have hp₂ : |p^2|≤N^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp _
  have hq₂ : |q^2|≤((1+M)*N)^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hq _
  have hz : |z|≤(2+M)*N^2 := by
    change |2*deriv h u*p+deriv (deriv G) u*p^2|≤_
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (hD hu) (by norm_num)) hp (abs_nonneg _)
        (show 0≤2*N by positivity))
      (mul_le_mul (hGdd hu) hp₂ (abs_nonneg _) hM₀)).trans_eq (by ring)
  have hT : |normalizedRealReturnTangent G h x|≤T*N := by
    simpa only [iteratedDeriv_zero] using
      normalizedRealReturnTangent_uniform_spatial_one hG hh hb hM hN hs hU hV hJ hJ₁ 0 (by decide) x hx
  have hT₀ : 0≤T := by dsimp only [T]; positivity
  change |(2*deriv h v*q+deriv (deriv G) v*q^2+deriv G v*z-
    2*normalizedRealReturnTangent G h x*h 1)/G 1|≤_
  rw [abs_div]
  let S := 2*(1+M)+M*(1+M)^2+M*(2+M)+2*T
  have hS : 0≤S := by dsimp only [S]; positivity
  calc
    _ ≤ (S*N^2)/b := by
      apply div_le_div₀ (mul_nonneg hS (sq_nonneg N)) _ hb hs
      refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
      simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have ha := mul_le_mul (mul_le_mul_of_nonneg_left (hD hv) (by norm_num)) hq
        (abs_nonneg _) (show 0≤2*N by positivity)
      have hb' := mul_le_mul (hGdd hv) hq₂ (abs_nonneg _) hM₀
      have hc := mul_le_mul (hGd hv) hz (abs_nonneg _) hM₀
      have hd' := mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) (hVal h1)
        (abs_nonneg _) (show 0≤2*(T*N) by positivity)
      exact (add_le_add (add_le_add (add_le_add ha hb') hc) hd').trans_eq (by ring)
    _ = _ := by dsimp only [K,S]; ring

#print axioms normalizedRealReturnCurvature_uniform_weak

/-- The linear acceleration term needs only a bound on its values. -/
theorem normalizedRealReturnTangent_uniform_spatial_zero {G z : ℝ→ℝ} {b M N : ℝ}
    (hb : 0<b) (hM : 1≤M) (hN : 0≤N) (hs : b≤|G 1|)
    (hU : MapsTo (fun x => G 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => G (G 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hJ : FiniteJetBound 2 G (Icc (-1:ℝ) 1) M) (hZ : FiniteJetBound 0 z (Icc (-1:ℝ) 1) N) :
    FiniteJetBound 0 (normalizedRealReturnTangent G z) (Icc (-1:ℝ) 1)
      (b⁻¹*(1+M+M^2+M/b)*N) := by
  intro j hj x hx
  rw [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero]
  let I := Icc (-1:ℝ) 1
  let u := G 1*x
  let v := G u
  have hM₀ : 0≤M := zero_le_one.trans hM
  have hu : u∈I := hU hx
  have hv : v∈I := hV hx
  have h1 : (1:ℝ)∈I := by norm_num [I]
  have hd {y : ℝ} (hy : y∈I) : |deriv G y|≤M := by
    simpa only [iteratedDeriv_one] using hJ 1 (by decide) y hy
  have hz {y : ℝ} (hy : y∈I) : |z y|≤N := by
    simpa only [iteratedDeriv_zero] using hZ 0 le_rfl y hy
  have hGv : |G v|≤M := by simpa only [iteratedDeriv_zero] using hJ 0 (by decide) v hv
  have hR : |normalizedRealReturn G x|≤M/b := by
    change |G v/G 1|≤_
    rw [abs_div]
    exact div_le_div₀ hM₀ hGv hb hs
  have hA : |deriv G v*deriv G u*x-normalizedRealReturn G x|≤M^2+M/b := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    have hQ := mul_le_mul (hd hv) (hd hu) (abs_nonneg _) hM₀
    have hQ' := (mul_le_of_le_one_right
      (mul_nonneg (abs_nonneg (deriv G v)) (abs_nonneg (deriv G u))) (abs_le.mpr hx)).trans hQ
    exact (add_le_add hQ' hR).trans_eq (by ring)
  change |(z v+deriv G v*z u+z 1*(deriv G v*deriv G u*x-normalizedRealReturn G x))/G 1|≤_
  rw [abs_div]
  calc
    _ ≤ ((1+M+M^2+M/b)*N)/b := by
      apply div_le_div₀ (show 0≤(1+M+M^2+M/b)*N by positivity) _ hb hs
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul,abs_mul]
      exact (add_le_add (add_le_add (hz hv) (mul_le_mul (hd hv) (hz hu)
        (abs_nonneg _) hM₀)) (mul_le_mul (hz h1) hA (abs_nonneg _) hN)).trans_eq (by ring)
    _ = _ := by ring

#print axioms normalizedRealReturnTangent_uniform_spatial_zero

end
end FeigenbaumTangency
