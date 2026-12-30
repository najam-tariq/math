import Witness.LanfordNonlinearJetRecurrence

namespace FeigenbaumTangency
open Set Function
open scoped NNReal
noncomputable section

private def fourthPairVector (H G : ℝ→ℝ) (x : ℝ) : Fin 9 → ℝ :=
  let s := G 1
  let u := s*x
  let v := G u
  ![s,iteratedDeriv 1 G v,iteratedDeriv 2 G v,iteratedDeriv 3 G v,
    iteratedDeriv 1 G u,iteratedDeriv 2 G u,iteratedDeriv 3 G u,
    iteratedDeriv 4 H v,iteratedDeriv 4 H u]

private def fourthPairPolynomial (z : Fin 9 → ℝ) : ℝ :=
  (z 0)^3*(z 7*(z 4)^4+6*z 3*(z 4)^2*z 5+
    3*z 2*(z 5)^2+4*z 2*z 4*z 6+z 1*z 8)

private theorem fourthPairPolynomial_lipschitz (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L fourthPairPolynomial (Metric.closedBall 0 R) := by
  have h : ContDiff ℝ 1 fourthPairPolynomial := by unfold fourthPairPolynomial; fun_prop
  exact h.contDiffOn.exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)

set_option maxHeartbeats 600000 in
private theorem fourthPair_formula {G H : ℝ→ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G) (hH : ContDiff ℝ shapeSmoothOrder H)
    (hs : G 1≠0) (x : ℝ) :
    let s := G 1
    let u := s*x
    let v := G u
    iteratedDeriv 4 (normalizedRealReturn G) x =
      s^3*(iteratedDeriv 4 (G-H) v*(iteratedDeriv 1 G u)^4+
        iteratedDeriv 1 G v*iteratedDeriv 4 (G-H) u)+
        fourthPairPolynomial (fourthPairVector H G x) := by
  dsimp only
  let s := G 1
  let u := s*x
  let v := G u
  have h4 : (4:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hu := iteratedDeriv_sub (hG.of_le h4).contDiffAt (hH.of_le h4).contDiffAt (x:=u)
  have hv := iteratedDeriv_sub (hG.of_le h4).contDiffAt (hH.of_le h4).contDiffAt (x:=v)
  have hp : fourthPairPolynomial (fourthPairVector H G x)=s^3*(
      iteratedDeriv 4 H v*(iteratedDeriv 1 G u)^4+6*iteratedDeriv 3 G v*(iteratedDeriv 1 G u)^2*iteratedDeriv 2 G u+
      3*iteratedDeriv 2 G v*(iteratedDeriv 2 G u)^2+4*iteratedDeriv 2 G v*iteratedDeriv 1 G u*iteratedDeriv 3 G u+
      iteratedDeriv 1 G v*iteratedDeriv 4 H u) := rfl
  have hb := real_normalized_fourth_formula hG hs x
  change iteratedDeriv 4 (normalizedRealReturn G) x=s^3*(
    iteratedDeriv 4 G v*(iteratedDeriv 1 G u)^4+6*iteratedDeriv 3 G v*(iteratedDeriv 1 G u)^2*iteratedDeriv 2 G u+
    3*iteratedDeriv 2 G v*(iteratedDeriv 2 G u)^2+4*iteratedDeriv 2 G v*iteratedDeriv 1 G u*iteratedDeriv 3 G u+
    iteratedDeriv 1 G v*iteratedDeriv 4 G u) at hb
  change iteratedDeriv 4 (normalizedRealReturn G) x=s^3*(
    iteratedDeriv 4 (G-H) v*(iteratedDeriv 1 G u)^4+iteratedDeriv 1 G v*iteratedDeriv 4 (G-H) u)+
    fourthPairPolynomial (fourthPairVector H G x)
  rw [hb,hp,hu,hv]
  ring

private theorem fourthPair_deriv_lip {G : ℝ→ℝ}
    (hG : ContDiff ℝ shapeSmoothOrder G) {j : ℕ} {M : ℝ}
    (hM : ∀ z∈Icc (-1:ℝ) 1, |iteratedDeriv (j+1) G z|≤M)
    {x y : ℝ} (hx : x∈Icc (-1:ℝ) 1) (hy : y∈Icc (-1:ℝ) 1) :
    |iteratedDeriv j G y-iteratedDeriv j G x|≤M*|y-x| := by
  have hd := (smooth_real_iteratedDeriv hG j).differentiable (by simp [shapeSmoothOrder])
  have hB (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) : ‖deriv (iteratedDeriv j G) u‖≤M := by
    rw [Real.norm_eq_abs,←iteratedDeriv_succ]
    exact hM u hu
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => hd u) hB (convex_Icc (-1:ℝ) 1) hx hy
  simpa only [Real.norm_eq_abs] using h


set_option maxHeartbeats 800000 in
/-- The strong fourth-jet bound for pairs. The fifth bound is needed
only for the first map, at the moving evaluation points. -/
theorem LanfordBranchSetup.real_nonlinear_top_fourth_secant_bound
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {J : ℝ} (hJ : 0≤J) :
    ∃ C≥0, ∀ h₁ h₂ : oldSmoothEvenDirections,
      oldDirectionJetNorm 4 h₁≤(1:ℝ)/100 → oldDirectionJetNorm 4 h₂≤(1:ℝ)/100 →
      (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+h₁.val) x|≤J) →
      ∀ x∈Icc (-1:ℝ) 1,
        |iteratedDeriv 4 (normalizedRealReturn (F+h₂.val)-normalizedRealReturn (F+h₁.val)) x|
          ≤(7:ℝ)/10*oldDirectionJetNorm 4 (h₂-h₁)+C*oldDirectionJetNorm 3 (h₂-h₁) := by
  let I := Icc (-1:ℝ) 1
  have hF := B.branch.smoothF
  obtain ⟨M,hM,hBase⟩ := exists_finite_jet_bound hF 4 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let D := M+1+J
  have hD : 1≤D := by dsimp [D]; linarith
  have hD0 : 0≤D := zero_le_one.trans hD
  obtain ⟨L,hLip⟩ := fourthPairPolynomial_lipschitz D
  let C := (L:ℝ)*(1+D*(1+D))
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro h₁ h₂ hp₁ hp₂ h5 x hx
  let G₁ := F+h₁.val
  let G₂ := F+h₂.val
  let E := oldDirectionJetNorm 3 (h₂-h₁)
  let K := oldDirectionJetNorm 4 (h₂-h₁)
  let s₁ := G₁ 1
  let s₂ := G₂ 1
  let u₁ := s₁*x
  let u₂ := s₂*x
  let v₁ := G₁ u₁
  let v₂ := G₂ u₂
  have hE : 0≤E := norm_nonneg _
  have hK : 0≤K := norm_nonneg _
  have hGs (h : oldSmoothEvenDirections) : ContDiff ℝ shapeSmoothOrder (F+h.val) := hF.add h.property.1
  have hAdd (h : oldSmoothEvenDirections) (j : ℕ) (y : ℝ) :
      iteratedDeriv j (F+h.val) y=iteratedDeriv j F y+iteratedDeriv j h.val y := by
    have hj : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    exact iteratedDeriv_add (hF.of_le hj).contDiffAt (h.property.1.of_le hj).contDiffAt
  have hNorm (h : oldSmoothEvenDirections) (hp : oldDirectionJetNorm 4 h≤(1:ℝ)/100)
      (j : ℕ) (hj : j≤4) (y : ℝ) (hy : y∈I) : |iteratedDeriv j (F+h.val) y|≤D := by
    rw [hAdd]
    exact (abs_add_le _ _).trans ((add_le_add (hBase j hj y hy)
      ((oldDirectionJetNorm_bound 4 h j hj y hy).trans hp)).trans (by dsimp [D]; linarith))
  have hDom (h : oldSmoothEvenDirections) (hp : oldDirectionJetNorm 4 h≤(1:ℝ)/100) :
      MapsTo (F+h.val) I I :=
    B.small_even_perturbation_maps_old h ⟨oldDirectionJetNorm_nonneg _ _,hp.trans (by norm_num)⟩
      ((oldDirectionJetNorm_bound 4 h).weaken (by omega) le_rfl)
  have hs0 : |F 1|≤(2:ℝ)/5 := by
    rw [B.branch.right_endpoint,abs_neg,abs_of_pos B.branch.scale_pos]
    exact B.scale_interval.2.le
  have hScale (h : oldSmoothEvenDirections) (hp : oldDirectionJetNorm 4 h≤(1:ℝ)/100) :
      |(F+h.val) 1|≤(41:ℝ)/100 ∧ (F+h.val) 1≠0 := by
    have hd : |h.val 1|≤(1:ℝ)/100 := by
      simpa only [iteratedDeriv_zero] using ((oldDirectionJetNorm_bound 4 h 0 (by norm_num) 1 (by norm_num)).trans hp)
    refine ⟨(abs_add_le _ _).trans (by linarith only [hs0,hd]),ne_of_lt ?_⟩
    change F 1+h.val 1<0
    rw [B.branch.right_endpoint]
    linarith only [B.scale_interval.1,(abs_le.mp hd).2]
  have hs₁ := hScale h₁ hp₁
  have hs₂ := hScale h₂ hp₂
  have hU (s : ℝ) (hs : |s|≤(41:ℝ)/100) : |s*x|≤(41:ℝ)/100 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hs
  have hu₁ : u₁∈I := abs_le.mp ((hU _ hs₁.1).trans (by norm_num))
  have hu₂ : u₂∈I := abs_le.mp ((hU _ hs₂.1).trans (by norm_num))
  have hv₁ : v₁∈I := hDom h₁ hp₁ hu₁
  have hv₂ : v₂∈I := hDom h₂ hp₂ hu₂
  have hGdiff : G₂-G₁=(h₂-h₁).val := by
    funext z
    change F z+h₂.val z-(F z+h₁.val z)=h₂.val z-h₁.val z
    ring
  have hSub (j : ℕ) (z : ℝ) :
      iteratedDeriv j G₂ z-iteratedDeriv j G₁ z=iteratedDeriv j (h₂-h₁).val z := by
    rw [←hGdiff]
    have hj : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    exact (iteratedDeriv_sub ((hGs h₂).of_le hj).contDiffAt ((hGs h₁).of_le hj).contDiffAt).symm
  have hGΔ (j : ℕ) (hj : j≤3) (z : ℝ) (hz : z∈I) :
      |iteratedDeriv j G₂ z-iteratedDeriv j G₁ z|≤E := by
    rw [hSub]
    exact oldDirectionJetNorm_bound 3 (h₂-h₁) j hj z hz
  have hSD : |s₂-s₁|≤E := by
    simpa only [s₁,s₂,iteratedDeriv_zero] using hGΔ 0 (by norm_num) 1 (by norm_num [I])
  have hUD : |u₂-u₁|≤E := by
    dsimp only [u₁,u₂]
    rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hSD
  have hLip₁ (j : ℕ) (hj : j≤4) (y y' : ℝ) (hy : y∈I) (hy' : y'∈I) :
      |iteratedDeriv j G₁ y'-iteratedDeriv j G₁ y|≤D*|y'-y| := by
    refine fourthPair_deriv_lip (hGs h₁) (fun z hz => ?_) hy hy'
    by_cases hi : j+1≤4
    · exact hNorm h₁ hp₁ _ hi _ hz
    · rw [show j+1=5 by omega]
      exact (h5 z hz).trans (by dsimp [D]; linarith)
  have hVD : |v₂-v₁|≤(1+D)*E := by
    have h := hLip₁ 0 (by norm_num) u₁ u₂ hu₁ hu₂
    have hh := hGΔ 0 (by norm_num) u₂ hu₂
    simp only [iteratedDeriv_zero] at h hh
    change |G₂ u₂-G₁ u₁|≤_
    rw [show G₂ u₂-G₁ u₁=(G₂ u₂-G₁ u₂)+(G₁ u₂-G₁ u₁) by ring]
    exact ((abs_add_le _ _).trans (add_le_add hh
      (h.trans (mul_le_mul_of_nonneg_left hUD hD0)))).trans_eq (by ring)
  have hUD' : |u₂-u₁|≤(1+D)*E :=
    hUD.trans (by nlinarith only [mul_nonneg hD0 hE])
  have hWide (j : ℕ) (hj : j≤3) (z z' : ℝ) (hz : z∈I) (hz' : z'∈I)
      (hd : |z'-z|≤(1+D)*E) :
      |iteratedDeriv j G₂ z'-iteratedDeriv j G₁ z|≤(1+D*(1+D))*E := by
    rw [show iteratedDeriv j G₂ z'-iteratedDeriv j G₁ z=
      (iteratedDeriv j G₂ z'-iteratedDeriv j G₁ z')+(iteratedDeriv j G₁ z'-iteratedDeriv j G₁ z) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (hGΔ j hj z' hz')
      ((hLip₁ j (hj.trans (by omega)) z z' hz hz').trans (mul_le_mul_of_nonneg_left hd hD0)))).trans_eq (by ring)
  have hRef (z z' : ℝ) (hz : z∈I) (hz' : z'∈I) (hd : |z'-z|≤(1+D)*E) :
      |iteratedDeriv 4 G₁ z'-iteratedDeriv 4 G₁ z|≤(1+D*(1+D))*E :=
    ((hLip₁ 4 le_rfl z z' hz hz').trans (mul_le_mul_of_nonneg_left hd hD0)).trans
      (by linarith only [hE])
  have hBig : E≤(1+D*(1+D))*E := by
    nlinarith only [mul_nonneg (mul_nonneg hD0 (by linarith : 0≤1+D)) hE]
  have hP₁ : ‖fourthPairVector G₁ G₁ x‖≤D := by
    apply (pi_norm_le_iff_of_nonneg hD0).2
    intro j
    rw [Real.norm_eq_abs]
    fin_cases j
    · change |s₁|≤D
      exact hs₁.1.trans (by linarith only [hD])
    · change |iteratedDeriv 1 G₁ v₁|≤D
      exact hNorm h₁ hp₁ 1 (by decide) v₁ hv₁
    · change |iteratedDeriv 2 G₁ v₁|≤D
      exact hNorm h₁ hp₁ 2 (by decide) v₁ hv₁
    · change |iteratedDeriv 3 G₁ v₁|≤D
      exact hNorm h₁ hp₁ 3 (by decide) v₁ hv₁
    · change |iteratedDeriv 1 G₁ u₁|≤D
      exact hNorm h₁ hp₁ 1 (by decide) u₁ hu₁
    · change |iteratedDeriv 2 G₁ u₁|≤D
      exact hNorm h₁ hp₁ 2 (by decide) u₁ hu₁
    · change |iteratedDeriv 3 G₁ u₁|≤D
      exact hNorm h₁ hp₁ 3 (by decide) u₁ hu₁
    · change |iteratedDeriv 4 G₁ v₁|≤D
      exact hNorm h₁ hp₁ 4 (by decide) v₁ hv₁
    · change |iteratedDeriv 4 G₁ u₁|≤D
      exact hNorm h₁ hp₁ 4 (by decide) u₁ hu₁
  have hP₂ : ‖fourthPairVector G₁ G₂ x‖≤D := by
    apply (pi_norm_le_iff_of_nonneg hD0).2
    intro j
    rw [Real.norm_eq_abs]
    fin_cases j
    · change |s₂|≤D
      exact hs₂.1.trans (by linarith only [hD])
    · change |iteratedDeriv 1 G₂ v₂|≤D
      exact hNorm h₂ hp₂ 1 (by decide) v₂ hv₂
    · change |iteratedDeriv 2 G₂ v₂|≤D
      exact hNorm h₂ hp₂ 2 (by decide) v₂ hv₂
    · change |iteratedDeriv 3 G₂ v₂|≤D
      exact hNorm h₂ hp₂ 3 (by decide) v₂ hv₂
    · change |iteratedDeriv 1 G₂ u₂|≤D
      exact hNorm h₂ hp₂ 1 (by decide) u₂ hu₂
    · change |iteratedDeriv 2 G₂ u₂|≤D
      exact hNorm h₂ hp₂ 2 (by decide) u₂ hu₂
    · change |iteratedDeriv 3 G₂ u₂|≤D
      exact hNorm h₂ hp₂ 3 (by decide) u₂ hu₂
    · change |iteratedDeriv 4 G₁ v₂|≤D
      exact hNorm h₁ hp₁ 4 (by decide) v₂ hv₂
    · change |iteratedDeriv 4 G₁ u₂|≤D
      exact hNorm h₁ hp₁ 4 (by decide) u₂ hu₂
  have hPD : ‖fourthPairVector G₁ G₂ x-fourthPairVector G₁ G₁ x‖≤(1+D*(1+D))*E := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    rw [Real.norm_eq_abs]
    fin_cases j
    · change |s₂-s₁|≤_
      exact hSD.trans hBig
    · change |iteratedDeriv 1 G₂ v₂-iteratedDeriv 1 G₁ v₁|≤_
      exact hWide 1 (by decide) v₁ v₂ hv₁ hv₂ hVD
    · change |iteratedDeriv 2 G₂ v₂-iteratedDeriv 2 G₁ v₁|≤_
      exact hWide 2 (by decide) v₁ v₂ hv₁ hv₂ hVD
    · change |iteratedDeriv 3 G₂ v₂-iteratedDeriv 3 G₁ v₁|≤_
      exact hWide 3 (by decide) v₁ v₂ hv₁ hv₂ hVD
    · change |iteratedDeriv 1 G₂ u₂-iteratedDeriv 1 G₁ u₁|≤_
      exact hWide 1 (by decide) u₁ u₂ hu₁ hu₂ hUD'
    · change |iteratedDeriv 2 G₂ u₂-iteratedDeriv 2 G₁ u₁|≤_
      exact hWide 2 (by decide) u₁ u₂ hu₁ hu₂ hUD'
    · change |iteratedDeriv 3 G₂ u₂-iteratedDeriv 3 G₁ u₁|≤_
      exact hWide 3 (by decide) u₁ u₂ hu₁ hu₂ hUD'
    · change |iteratedDeriv 4 G₁ v₂-iteratedDeriv 4 G₁ v₁|≤_
      exact hRef v₁ v₂ hv₁ hv₂ hVD
    · change |iteratedDeriv 4 G₁ u₂-iteratedDeriv 4 G₁ u₁|≤_
      exact hRef u₁ u₂ hu₁ hu₂ hUD'
  have hP : |fourthPairPolynomial (fourthPairVector G₁ G₂ x)-fourthPairPolynomial (fourthPairVector G₁ G₁ x)|≤C*E := by
    have hh := hLip.dist_le_mul _ (Metric.mem_closedBall.mpr (by simpa using hP₂))
      _ (Metric.mem_closedBall.mpr (by simpa using hP₁))
    rw [Real.dist_eq,dist_eq_norm] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left hPD (NNReal.coe_nonneg L))).trans_eq (by dsimp only [C]; ring)
  have hSl (z : ℝ) (hz : z∈I) : |iteratedDeriv 1 G₂ z|≤(37:ℝ)/10*|z|+1/100 := by
    rw [hAdd,iteratedDeriv_one]
    exact (abs_add_le _ _).trans (add_le_add (B.slope_abs_upper HB (abs_le.mpr hz))
      (by simpa only [iteratedDeriv_one] using (oldDirectionJetNorm_bound 4 h₂ 1 (by decide) z hz).trans hp₂))
  have hSu : |iteratedDeriv 1 G₂ u₂|≤(31:ℝ)/20 := (hSl _ hu₂).trans (by linarith only [hU _ hs₂.1])
  have hSv : |iteratedDeriv 1 G₂ v₂|≤(19:ℝ)/5 := (hSl _ hv₂).trans (by linarith only [(abs_le.mpr hv₂)])
  have ha : |iteratedDeriv 4 (G₂-G₁) v₂*(iteratedDeriv 1 G₂ u₂)^4|≤K*((31:ℝ)/20)^4 := by
    rw [abs_mul,abs_pow,hGdiff]
    exact mul_le_mul (oldDirectionJetNorm_bound 4 (h₂-h₁) 4 le_rfl _ hv₂)
      (pow_le_pow_left₀ (abs_nonneg _) hSu _) (pow_nonneg (abs_nonneg _) _) hK
  have hb : |iteratedDeriv 1 G₂ v₂*iteratedDeriv 4 (G₂-G₁) u₂|≤((19:ℝ)/5)*K := by
    rw [abs_mul,hGdiff]
    exact mul_le_mul hSv (oldDirectionJetNorm_bound 4 (h₂-h₁) 4 le_rfl _ hu₂)
      (abs_nonneg _) (by norm_num)
  let T := s₂^3*(iteratedDeriv 4 (G₂-G₁) v₂*(iteratedDeriv 1 G₂ u₂)^4+
                  iteratedDeriv 1 G₂ v₂*iteratedDeriv 4 (G₂-G₁) u₂)
  have hT : |T|≤(7:ℝ)/10*K := by
    dsimp only [T]
    rw [abs_mul,abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs₂.1 _)
      ((abs_add_le _ _).trans (add_le_add ha hb)) (abs_nonneg _) (by norm_num)).trans
      (by norm_num; linarith only [hK])
  have hForm₁ := fourthPair_formula (hGs h₁) (hGs h₁) hs₁.2 x
  have hForm₂ := fourthPair_formula (hGs h₂) (hGs h₁) hs₂.2 x
  rw [sub_self] at hForm₁
  simp only [iteratedDeriv_const_zero,zero_mul,mul_zero,add_zero,zero_add] at hForm₁
  change iteratedDeriv 4 (normalizedRealReturn G₁) x=fourthPairPolynomial (fourthPairVector G₁ G₁ x) at hForm₁
  change iteratedDeriv 4 (normalizedRealReturn G₂) x=T+fourthPairPolynomial (fourthPairVector G₁ G₂ x) at hForm₂
  change |iteratedDeriv 4 (normalizedRealReturn G₂-normalizedRealReturn G₁) x|≤_
  have h4 : (4:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hR (G : ℝ → ℝ) (hG : ContDiff ℝ shapeSmoothOrder G) :
      ContDiff ℝ shapeSmoothOrder (normalizedRealReturn G) :=
    (hG.comp (hG.comp (contDiff_const.mul contDiff_id))).div_const _
  rw [iteratedDeriv_sub ((hR G₂ (hGs _)).of_le h4).contDiffAt
    ((hR G₁ (hGs _)).of_le h4).contDiffAt,hForm₂,hForm₁,add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add hT hP)

#print axioms LanfordBranchSetup.real_nonlinear_top_fourth_secant_bound


end
end FeigenbaumTangency
