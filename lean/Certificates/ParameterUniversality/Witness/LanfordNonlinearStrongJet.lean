import Witness.LanfordNonlinearTopFormula
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace FeigenbaumTangency
open Set Function
open scoped NNReal
noncomputable section

private theorem fixed_jet_value_difference {F : ℝ→ℝ} (hF : ContDiff ℝ shapeSmoothOrder F) {M : ℝ}
    (hB : FiniteJetBound 5 F (Icc (-1:ℝ) 1) M) {j : ℕ} (hj : j≤4)
    {x y : ℝ} (hx : x∈Icc (-1:ℝ) 1) (hy : y∈Icc (-1:ℝ) 1) :
    |iteratedDeriv j F y-iteratedDeriv j F x|≤M*|y-x| := by
  have hd := (smooth_real_iteratedDeriv hF j).differentiable (by simp [shapeSmoothOrder])
  have hdB (u : ℝ) (hu : u∈Icc (-1:ℝ) 1) : ‖deriv (iteratedDeriv j F) u‖≤M := by
    rw [Real.norm_eq_abs,←iteratedDeriv_succ]
    exact hB (j+1) (by omega) u hu
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => hd u) hdB
    (convex_Icc (-1:ℝ) 1) hx hy
  simpa only [Real.norm_eq_abs] using h

private def lowFourthVector (F G : ℝ→ℝ) (x : ℝ) : Fin 9 → ℝ :=
  let s := G 1
  let u := s*x
  let v := G u
  ![s,iteratedDeriv 1 G v,iteratedDeriv 2 G v,iteratedDeriv 3 G v,
    iteratedDeriv 1 G u,iteratedDeriv 2 G u,iteratedDeriv 3 G u,
    iteratedDeriv 4 F v,iteratedDeriv 4 F u]

private def lowFourthPolynomial (z : Fin 9 → ℝ) : ℝ :=
  (z 0)^3*(z 7*(z 4)^4+6*z 3*(z 4)^2*z 5+
    3*z 2*(z 5)^2+4*z 2*z 4*z 6+z 1*z 8)

private theorem lowFourthPolynomial_lipschitz {D : ℝ} :
    ∃ L : ℝ≥0, LipschitzOnWith L lowFourthPolynomial (Metric.closedBall 0 D) := by
  have h : ContDiff ℝ 1 lowFourthPolynomial := by unfold lowFourthPolynomial; fun_prop
  exact h.contDiffOn.exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)

private theorem lowFourthPolynomial_base {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hs : F 1≠0) (x : ℝ) :
    iteratedDeriv 4 (normalizedRealReturn F) x = lowFourthPolynomial (lowFourthVector F F x) := by
  rw [real_normalized_fourth_formula hF hs]
  rfl

private theorem lowFourthPolynomial_perturbed {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h)
    (hs : (F+h) 1≠0) (x : ℝ) :
    let G := F+h
    let s := G 1
    let u := s*x
    let v := G u
    iteratedDeriv 4 (normalizedRealReturn G) x =
      s^3*(iteratedDeriv 4 h v*(iteratedDeriv 1 G u)^4+
        iteratedDeriv 1 G v*iteratedDeriv 4 h u)+lowFourthPolynomial (lowFourthVector F G x) := by
  dsimp only
  have h4 : (4:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  rw [real_normalized_fourth_formula (show ContDiff ℝ shapeSmoothOrder (F+h) from hF.add hh) hs]
  let s := (F+h) 1
  let u := s*x
  let v := (F+h) u
  change s^3*(iteratedDeriv 4 (F+h) v*(iteratedDeriv 1 (F+h) u)^4+
    6*iteratedDeriv 3 (F+h) v*(iteratedDeriv 1 (F+h) u)^2*iteratedDeriv 2 (F+h) u+
    3*iteratedDeriv 2 (F+h) v*(iteratedDeriv 2 (F+h) u)^2+
    4*iteratedDeriv 2 (F+h) v*iteratedDeriv 1 (F+h) u*iteratedDeriv 3 (F+h) u+
    iteratedDeriv 1 (F+h) v*iteratedDeriv 4 (F+h) u)=_
  rw [iteratedDeriv_add ((hF.of_le h4).contDiffAt (x:=v)) (hh.of_le h4).contDiffAt,
      iteratedDeriv_add ((hF.of_le h4).contDiffAt (x:=u)) (hh.of_le h4).contDiffAt]
  change _ = s^3*(iteratedDeriv 4 h v*(iteratedDeriv 1 (F+h) u)^4+
    iteratedDeriv 1 (F+h) v*iteratedDeriv 4 h u)+
    s^3*(iteratedDeriv 4 F v*(iteratedDeriv 1 (F+h) u)^4+
    6*iteratedDeriv 3 (F+h) v*(iteratedDeriv 1 (F+h) u)^2*iteratedDeriv 2 (F+h) u+
    3*iteratedDeriv 2 (F+h) v*(iteratedDeriv 2 (F+h) u)^2+
    4*iteratedDeriv 2 (F+h) v*iteratedDeriv 1 (F+h) u*iteratedDeriv 3 (F+h) u+
    iteratedDeriv 1 (F+h) v*iteratedDeriv 4 F u)
  ring

private theorem iteratedDeriv_perturbed_add {F h : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (F+h) x=iteratedDeriv j F x+iteratedDeriv j h x := by
  have hj : (j:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  exact iteratedDeriv_add (hf.of_le hj).contDiffAt (hh.of_le hj).contDiffAt

set_option maxHeartbeats 600000 in
private theorem old_jet_lowFourth_control {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) {M E : ℝ}
    (hM : 1≤M) (hE : E∈Icc (0:ℝ) 1)
    (hB : FiniteJetBound 5 F (Icc (-1:ℝ) 1) M) (hJ : FiniteJetBound 3 h (Icc (-1:ℝ) 1) E)
    (hFm : MapsTo F (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hGm : MapsTo (F+h) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    ‖lowFourthVector F F x‖≤M+1 ∧ ‖lowFourthVector F (F+h) x‖≤M+1 ∧
      ‖lowFourthVector F (F+h) x-lowFourthVector F F x‖ ≤ (1+M*(1+M))*E := by
  let I := Icc (-1:ℝ) 1
  let G := F+h
  let s := F 1
  let s' := G 1
  let u := s*x
  let u' := s'*x
  let v := F u
  let v' := G u'
  have hM₀ : 0≤M := by linarith only [hM]
  have hD : 0≤1+M*(1+M) := by positivity
  have h1 : (1:ℝ)∈I := by norm_num [I]
  have hs : |s|≤1 := abs_le.mpr (hFm h1)
  have hs' : |s'|≤1 := abs_le.mpr (hGm h1)
  have hu : u∈I := by
    apply abs_le.mp
    change |s*x|≤1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hs
  have hu' : u'∈I := by
    apply abs_le.mp
    change |s'*x|≤1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hs'
  have hv : v∈I := hFm hu
  have hv' : v'∈I := hGm hu'
  have h0 (y : ℝ) (hy : y∈I) : |h y|≤E := by
    simpa only [iteratedDeriv_zero] using hJ 0 (by norm_num) y hy
  have hS : |s'-s|≤E := by
    change |F 1+h 1-F 1|≤E
    rw [add_sub_cancel_left]
    exact h0 1 h1
  have hU : |u'-u|≤E := by
    change |s'*x-s*x|≤E
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hS
  have hV : |v'-v|≤(1+M)*E := by
    have h0' := fixed_jet_value_difference hF hB (j:=0) (by norm_num) hu hu'
    simp only [iteratedDeriv_zero] at h0'
    change |F u'+h u'-F u|≤(1+M)*E
    rw [show F u'+h u'-F u=F u'-F u+h u' by ring]
    exact (abs_add_le _ _).trans ((add_le_add
      (h0'.trans (mul_le_mul_of_nonneg_left hU hM₀)) (h0 u' hu')).trans_eq (by ring))
  have hUl : |u'-u|≤(1+M)*E := hU.trans (by nlinarith only [mul_nonneg hM₀ hE.1])
  have hFj {j : ℕ} (hj : j≤5) {y : ℝ} (hy : y∈I) : |iteratedDeriv j F y|≤M+1 :=
    (hB j hj y hy).trans (by linarith)
  have hGj {j : ℕ} (hj : j≤3) {y : ℝ} (hy : y∈I) : |iteratedDeriv j G y|≤M+1 := by
    change |iteratedDeriv j (F+h) y|≤_
    rw [iteratedDeriv_perturbed_add hF hh]
    exact (abs_add_le _ _).trans (add_le_add (hB j (by omega) y hy) ((hJ j hj y hy).trans hE.2))
  have hGt {j : ℕ} (hj : j≤3) {y y' : ℝ} (hy : y∈I) (hy' : y'∈I) (hd : |y'-y|≤(1+M)*E) :
      |iteratedDeriv j G y'-iteratedDeriv j F y|≤(1+M*(1+M))*E := by
    change |iteratedDeriv j (F+h) y'-iteratedDeriv j F y|≤_
    rw [iteratedDeriv_perturbed_add hF hh]
    rw [show iteratedDeriv j F y'+iteratedDeriv j h y'-iteratedDeriv j F y =
      iteratedDeriv j F y'-iteratedDeriv j F y+iteratedDeriv j h y' by ring]
    exact (abs_add_le _ _).trans ((add_le_add
      ((fixed_jet_value_difference hF hB (by omega : j≤4) hy hy').trans
        (mul_le_mul_of_nonneg_left hd hM₀)) (hJ j hj y' hy')).trans_eq (by ring))
  have hFt {y y' : ℝ} (hy : y∈I) (hy' : y'∈I) (hd : |y'-y|≤(1+M)*E) :
      |iteratedDeriv 4 F y'-iteratedDeriv 4 F y|≤(1+M*(1+M))*E := by
    exact ((fixed_jet_value_difference hF hB le_rfl hy hy').trans
      (mul_le_mul_of_nonneg_left hd hM₀)).trans (by nlinarith only [hE.1])
  have hB₀ (i : Fin 9) : |lowFourthVector F F x i|≤M+1 := by
    fin_cases i
    · exact hs.trans (by linarith only [hM₀])
    · exact hFj (j:=1) (by decide) hv
    · exact hFj (j:=2) (by decide) hv
    · exact hFj (j:=3) (by decide) hv
    · exact hFj (j:=1) (by decide) hu
    · exact hFj (j:=2) (by decide) hu
    · exact hFj (j:=3) (by decide) hu
    · exact hFj (j:=4) (by decide) hv
    · exact hFj (j:=4) (by decide) hu
  have hB₁ (i : Fin 9) : |lowFourthVector F G x i|≤M+1 := by
    fin_cases i
    · exact hs'.trans (by linarith only [hM₀])
    · exact hGj (j:=1) (by decide) hv'
    · exact hGj (j:=2) (by decide) hv'
    · exact hGj (j:=3) (by decide) hv'
    · exact hGj (j:=1) (by decide) hu'
    · exact hGj (j:=2) (by decide) hu'
    · exact hGj (j:=3) (by decide) hu'
    · exact hFj (j:=4) (by decide) hv'
    · exact hFj (j:=4) (by decide) hu'
  have hDelta (i : Fin 9) : |(lowFourthVector F G x-lowFourthVector F F x) i|≤(1+M*(1+M))*E := by
    fin_cases i
    · exact hS.trans (by nlinarith only [mul_nonneg (mul_nonneg hM₀ (by positivity : 0≤1+M)) hE.1])
    · exact hGt (j:=1) (by decide) hv hv' hV
    · exact hGt (j:=2) (by decide) hv hv' hV
    · exact hGt (j:=3) (by decide) hv hv' hV
    · exact hGt (j:=1) (by decide) hu hu' hUl
    · exact hGt (j:=2) (by decide) hu hu' hUl
    · exact hGt (j:=3) (by decide) hu hu' hUl
    · exact hFt hv hv' hV
    · exact hFt hu hu' hUl
  exact ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => by rw [Real.norm_eq_abs]; exact hB₀ i),
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => by rw [Real.norm_eq_abs]; exact hB₁ i),
    (pi_norm_le_iff_of_nonneg (mul_nonneg hD hE.1)).2 (fun i => by rw [Real.norm_eq_abs]; exact hDelta i)⟩

/-- The actual nonlinear return retains strict contraction on the top
fourth derivative. Only the third-jet perturbation needs to be small. -/
theorem LanfordBranchSetup.real_nonlinear_top_fourth_bound
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν) :
    ∃ C≥0, ∀ (h : oldSmoothEvenDirections) (E J : ℝ),
      E∈Icc (0:ℝ) (1/100) → 0≤J → FiniteJetBound 3 h.val (Icc (-1:ℝ) 1) E →
      (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 4 h.val x|≤J) →
      ∀ x∈Icc (-1:ℝ) 1,
        |iteratedDeriv 4 (normalizedRealReturn (F+h.val)-normalizedRealReturn F) x|
          ≤ (7:ℝ)/10*J+C*E := by
  let I := Icc (-1:ℝ) 1
  have hF := B.branch.smoothF
  obtain ⟨M,hM,hB⟩ := exists_finite_jet_bound hF 5 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  have hM₀ : 0≤M := by linarith only [hM]
  obtain ⟨L,hL⟩ := lowFourthPolynomial_lipschitz (D:=M+1)
  let C := (L:ℝ)*(1+M*(1+M))
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,fun h E J hE hJ hLow hTop x hx => ?_⟩
  let G := F+h.val
  let s := G 1
  let u₁ := s*x
  let v₁ := G u₁
  have hG : ContDiff ℝ shapeSmoothOrder G := hF.add h.property.1
  have hGm : MapsTo G I I := B.small_even_perturbation_maps_old h ⟨hE.1,hE.2.trans (by norm_num)⟩
    (hLow.weaken (by decide : 2≤3) le_rfl)
  have hFm : MapsTo F I I := by
    intro y hy
    have hh := B.chart.old_mapsTo hy
    exact ⟨by linarith only [hh.1,B.branch.scale_lt_one],hh.2⟩
  have hh₁ : |h.val 1|≤E := by
    simpa only [iteratedDeriv_zero] using hLow 0 (by norm_num) 1 (by norm_num)
  have hS₀ : |F 1|≤(2:ℝ)/5 := by
    rw [B.branch.right_endpoint,abs_neg,abs_of_pos B.branch.scale_pos]
    exact B.scale_interval.2.le
  have hs : |s|≤(41:ℝ)/100 :=
    (abs_add_le (F 1) (h.val 1)).trans (by linarith only [hS₀,hh₁,hE.2])
  have hsn : s≠0 := by
    apply ne_of_lt
    change F 1+h.val 1<0
    rw [B.branch.right_endpoint]
    linarith only [B.scale_interval.1,(abs_le.mp hh₁).2,hE.2]
  have hU : |u₁|≤(41:ℝ)/100 := by
    change |s*x|≤_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hs
  have hUi : u₁∈I := abs_le.mp (hU.trans (by norm_num))
  have hVi : v₁∈I := hGm hUi
  have hg₁ (y : ℝ) (hy : y∈I) :
      |iteratedDeriv 1 G y|≤(37:ℝ)/10*|y|+E := by
    change |iteratedDeriv 1 (F+h.val) y|≤_
    rw [iteratedDeriv_perturbed_add hF h.property.1]
    exact (abs_add_le _ _).trans (add_le_add (by
      rw [iteratedDeriv_one]
      exact B.slope_abs_upper HB (abs_le.mpr hy)) (hLow 1 (by decide) y hy))
  have huD : |iteratedDeriv 1 G u₁|≤(31:ℝ)/20 :=
    (hg₁ _ hUi).trans (by linarith only [hU,hE.2])
  have hvD : |iteratedDeriv 1 G v₁|≤(19:ℝ)/5 :=
    (hg₁ _ hVi).trans (by have hv := abs_le.mpr hVi; linarith only [hv,hE.2])
  have hX : |iteratedDeriv 4 h.val v₁*(iteratedDeriv 1 G u₁)^4|≤J*((31:ℝ)/20)^4 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (hTop _ hVi) (pow_le_pow_left₀ (abs_nonneg _) huD 4)
      (pow_nonneg (abs_nonneg _) 4) hJ
  have hY : |iteratedDeriv 1 G v₁*iteratedDeriv 4 h.val u₁|≤((19:ℝ)/5)*J := by
    rw [abs_mul]
    exact mul_le_mul hvD (hTop _ hUi) (abs_nonneg _) (by norm_num)
  let A := s^3*(iteratedDeriv 4 h.val v₁*(iteratedDeriv 1 G u₁)^4+
    iteratedDeriv 1 G v₁*iteratedDeriv 4 h.val u₁)
  have hA : |A|≤(7:ℝ)/10*J := by
    rw [show A=s^3*_ from rfl,abs_mul,abs_pow]
    have hXY := (abs_add_le _ _).trans (add_le_add hX hY)
    have hAB := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 3) hXY
      (abs_nonneg _) (by norm_num : 0≤((41:ℝ)/100)^3)
    exact hAB.trans (by nlinarith only [hJ])
  obtain ⟨hFb,hGb,hΔ⟩ := old_jet_lowFourth_control hF h.property.1 hM
    ⟨hE.1,hE.2.trans (by norm_num)⟩ hB hLow hFm hGm hx
  have hFb' : lowFourthVector F F x∈Metric.closedBall 0 (M+1) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hFb
  have hGb' : lowFourthVector F G x∈Metric.closedBall 0 (M+1) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hGb
  have hDiff : |lowFourthPolynomial (lowFourthVector F G x)-lowFourthPolynomial (lowFourthVector F F x)|≤C*E := by
    have hb := (hL.dist_le_mul _ hGb' _ hFb')
    rw [Real.dist_eq,dist_eq_norm] at hb
    exact (hb.trans (mul_le_mul_of_nonneg_left hΔ (NNReal.coe_nonneg L))).trans_eq (by dsimp [C]; ring)
  have hRs {g : ℝ→ℝ} (hg : ContDiff ℝ shapeSmoothOrder g) :
      ContDiff ℝ shapeSmoothOrder (normalizedRealReturn g) :=
    (hg.comp (hg.comp (contDiff_const.mul contDiff_id))).div_const _
  have h4 : (4:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_sub (((hRs hG).of_le h4).contDiffAt) (((hRs hF).of_le h4).contDiffAt),
      lowFourthPolynomial_perturbed hF h.property.1 hsn,lowFourthPolynomial_base hF B.real_scale_ne_zero]
  change |A+lowFourthPolynomial (lowFourthVector F G x)-lowFourthPolynomial (lowFourthVector F F x)|≤_
  rw [add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add hA hDiff)

#print axioms LanfordBranchSetup.real_nonlinear_top_fourth_bound
end
end FeigenbaumTangency
