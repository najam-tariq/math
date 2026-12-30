import Witness.LanfordNonlinearStrongJet
import Witness.LanfordActualScaledLocalOrbit
import Witness.LanfordActualScaledLocalOrbit

namespace FeigenbaumTangency
open Set Function Filter
open scoped Topology
noncomputable section

private theorem jet_hasDerivAt {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    (n : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((smooth_real_iteratedDeriv hf n).differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt

private theorem normalized_return_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) :
    ContDiff ℝ shapeSmoothOrder (normalizedRealReturn f) :=
  (hf.comp (hf.comp (contDiff_const.mul contDiff_id))).div_const _

/-- The fifth chain rule, written with the two highest terms
separate for the strong-jet recurrence. -/
theorem real_fifth_chain_rule {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g) (x : ℝ) :
    iteratedDeriv 5 (f ∘ g) x =
      iteratedDeriv 5 f (g x)*(iteratedDeriv 1 g x)^5+
      iteratedDeriv 1 f (g x)*iteratedDeriv 5 g x+
      10*iteratedDeriv 4 f (g x)*(iteratedDeriv 1 g x)^3*iteratedDeriv 2 g x+
      15*iteratedDeriv 3 f (g x)*iteratedDeriv 1 g x*(iteratedDeriv 2 g x)^2+
      10*iteratedDeriv 3 f (g x)*(iteratedDeriv 1 g x)^2*iteratedDeriv 3 g x+
      10*iteratedDeriv 2 f (g x)*iteratedDeriv 2 g x*iteratedDeriv 3 g x+
      5*iteratedDeriv 2 f (g x)*iteratedDeriv 1 g x*iteratedDeriv 4 g x := by
  let A := fun n y => iteratedDeriv n f (g y)
  let B := fun n => iteratedDeriv n g
  have hA (n : ℕ) : HasDerivAt (A n) (A (n+1) x*B 1 x) x :=
    (jet_hasDerivAt hf n (g x)).comp x (jet_hasDerivAt hg 0 x)
  have hB (n : ℕ) : HasDerivAt (B n) (B (n+1) x) x := jet_hasDerivAt hg n x
  have h4 : iteratedDeriv 4 (f ∘ g)=
      fun y => A 4 y*(B 1 y)^4+6*A 3 y*(B 1 y)^2*B 2 y+
        3*A 2 y*(B 2 y)^2+4*A 2 y*B 1 y*B 3 y+A 1 y*B 4 y :=
    funext (real_fourth_chain_rule hf hg)
  have hA₁ := (hA 4).mul ((hB 1).pow 4)
  have hA₂ := (((hA 3).const_mul 6).mul ((hB 1).pow 2)).mul (hB 2)
  have hA₃ := ((hA 2).const_mul 3).mul ((hB 2).pow 2)
  have hA₄ := (((hA 2).const_mul 4).mul (hB 1)).mul (hB 3)
  have hA₅ := (hA 1).mul (hB 4)
  have h := ((((hA₁.add hA₂).add hA₃).add hA₄).add hA₅).deriv
  rw [show (5:ℕ)=4+1 by decide,iteratedDeriv_succ,h4]
  change deriv
    (fun y => (A 4*(B 1)^4+(fun t => 6*A 3 t)*(B 1)^2*B 2+
      (fun t => 3*A 2 t)*(B 2)^2+(fun t => 4*A 2 t)*B 1*B 3+A 1*B 4) y) x = _
  rw [h]
  simp only [Pi.pow_apply,Pi.mul_apply]
  dsimp only [A,B]
  ring

theorem real_normalized_fifth_formula {G : ℝ→ℝ} (hG : ContDiff ℝ shapeSmoothOrder G)
    (hs : G 1≠0) (x : ℝ) :
    let s := G 1
    let u := s*x
    let v := G u
    iteratedDeriv 5 (normalizedRealReturn G) x =
      s^4*(iteratedDeriv 5 G v*(iteratedDeriv 1 G u)^5+
        iteratedDeriv 1 G v*iteratedDeriv 5 G u+
        10*iteratedDeriv 4 G v*(iteratedDeriv 1 G u)^3*iteratedDeriv 2 G u+
        15*iteratedDeriv 3 G v*iteratedDeriv 1 G u*(iteratedDeriv 2 G u)^2+
        10*iteratedDeriv 3 G v*(iteratedDeriv 1 G u)^2*iteratedDeriv 3 G u+
        10*iteratedDeriv 2 G v*iteratedDeriv 2 G u*iteratedDeriv 3 G u+
        5*iteratedDeriv 2 G v*iteratedDeriv 1 G u*iteratedDeriv 4 G u) := by
  dsimp only
  have he : normalizedRealReturn G = fun x => (G 1)⁻¹*((G ∘ G) (G 1*x)) := by
    funext y
    unfold normalizedRealReturn
    rw [div_eq_mul_inv,mul_comm]
    rfl
  rw [he,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul ((hG.comp hG).of_le (by exact WithTop.coe_le_coe.mpr le_top))]
  dsimp only
  rw [real_fifth_chain_rule hG hG]
  field_simp


/-- Uniform absolute fifth-jet propagation. Smallness is imposed
only on the fourth jets, not on the initial fifth derivative. -/
theorem LanfordBranchSetup.real_nonlinear_top_fifth_bound
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν) :
    ∃ C≥0, ∀ h : oldSmoothEvenDirections, ∀ E∈Icc (0:ℝ) (1/100), ∀ J≥0,
      FiniteJetBound 4 h.val (Icc (-1:ℝ) 1) E →
      (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+h.val) x|≤J) →
      ∀ x∈Icc (-1:ℝ) 1,
        |iteratedDeriv 5 (normalizedRealReturn (F+h.val)) x|≤(1:ℝ)/2*J+C := by
  let I := Icc (-1:ℝ) 1
  have hF := B.branch.smoothF
  obtain ⟨M,hM,hBase⟩ := exists_finite_jet_bound hF 4 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let D := M+1
  have hD : 1≤D := by dsimp [D]; linarith only [hM]
  have hD0 : 0≤D := zero_le_one.trans hD
  refine ⟨50*D^5,by positivity,?_⟩
  intro h E hE J hJ hh hTop x hx
  let G := F+h.val
  let s := G 1
  let u₁ := s*x
  let v₁ := G u₁
  let A := fun j => iteratedDeriv j G u₁
  let Z := fun j => iteratedDeriv j G v₁
  have hG : ContDiff ℝ shapeSmoothOrder G := hF.add h.property.1
  have hGm : MapsTo G I I := B.small_even_perturbation_maps_old h
    ⟨hE.1,hE.2.trans (by norm_num)⟩ (hh.weaken (by decide : 2≤4) le_rfl)
  have hTip : |h.val 1|≤E := by
    simpa only [iteratedDeriv_zero] using hh 0 (by norm_num) 1 (by norm_num)
  have hScale : |F 1|≤(2:ℝ)/5 := by
    rw [B.branch.right_endpoint,abs_neg,abs_of_pos B.branch.scale_pos]
    exact B.scale_interval.2.le
  have hs : |s|≤(41:ℝ)/100 :=
    (abs_add_le (F 1) (h.val 1)).trans (by linarith only [hScale,hTip,hE.2])
  have hsn : s≠0 := by
    apply ne_of_lt
    change F 1+h.val 1<0
    rw [B.branch.right_endpoint]
    linarith only [B.scale_interval.1,(abs_le.mp hTip).2,hE.2]
  have hU : |u₁|≤(41:ℝ)/100 := by
    change |s*x|≤_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hs
  have hu : u₁∈I := abs_le.mp (hU.trans (by norm_num))
  have hv : v₁∈I := hGm hu
  have hAdd (j : ℕ) (z : ℝ) :
      iteratedDeriv j G z = iteratedDeriv j F z + iteratedDeriv j h.val z := by
    have hj : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    exact iteratedDeriv_add (hF.of_le hj).contDiffAt (h.property.1.of_le hj).contDiffAt
  have h4Bound (j : ℕ) (hj : j≤4) (z : ℝ) (hz : z∈I) : |iteratedDeriv j G z|≤D := by
    rw [hAdd]
    exact (abs_add_le _ _).trans (add_le_add (hBase j hj z hz) ((hh j hj z hz).trans (hE.2.trans (by norm_num))))
  have hA (j : ℕ) (hj : j≤4) : |A j|≤D := h4Bound j hj u₁ hu
  have hZ (j : ℕ) (hj : j≤4) : |Z j|≤D := h4Bound j hj v₁ hv
  have hSlope (z : ℝ) (hz : z∈I) : |iteratedDeriv 1 G z|≤(37:ℝ)/10*|z|+E := by
    rw [hAdd,iteratedDeriv_one]
    exact (abs_add_le _ _).trans (add_le_add (B.slope_abs_upper HB (abs_le.mpr hz))
      (by simpa only [iteratedDeriv_one] using hh 1 (by decide) z hz))
  have hA₁ : |A 1|≤(31:ℝ)/20 := (hSlope _ hu).trans (by linarith only [hU,hE.2])
  have hZ₁ : |Z 1|≤(19:ℝ)/5 := (hSlope _ hv).trans
    (by have hz := abs_le.mpr hv; linarith only [hz,hE.2])
  let T := Z 5*(A 1)^5+Z 1*A 5
  let R := 10*Z 4*(A 1)^3*A 2+15*Z 3*A 1*(A 2)^2+
           10*Z 3*(A 1)^2*A 3+10*Z 2*A 2*A 3+5*Z 2*A 1*A 4
  have hT : |s^4*T|≤1/2*J := by
    dsimp only [T]
    rw [abs_mul,abs_pow]
    have hx₁ : |Z 5*(A 1)^5|≤J*((31:ℝ)/20)^5 := by
      rw [abs_mul,abs_pow]
      exact mul_le_mul (hTop _ hv) (pow_le_pow_left₀ (abs_nonneg _) hA₁ 5)
        (pow_nonneg (abs_nonneg _) _) hJ
    have hx₂ : |Z 1*A 5|≤(19:ℝ)/5*J := by
      rw [abs_mul]
      exact mul_le_mul hZ₁ (hTop _ hu) (abs_nonneg _) (by norm_num)
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 4)
      ((abs_add_le _ _).trans (add_le_add hx₁ hx₂)) (abs_nonneg _) (by norm_num)).trans
      (by norm_num; linarith only [hJ])
  have hpw (j : ℕ) (hj : j≤5) : D^j≤D^5 := pow_right_mono₀ hD hj
  have hR₁ : |10*Z 4*(A 1)^3*A 2|≤10*D^5 := by
    simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    calc
      _ ≤10*D*D^3*D := by gcongr <;> first | exact hZ 4 (by decide) | exact hA 1 (by decide) | exact hA 2 (by decide)
      _ = _ := by ring
  have hR₂ : |15*Z 3*A 1*(A 2)^2|≤15*D^5 := by
    simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤15)]
    calc
      _ ≤15*D*D*D^2 := by gcongr <;> first | exact hZ 3 (by decide) | exact hA 1 (by decide) | exact hA 2 (by decide)
      _ = 15*D^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw 4 (by decide)) (by norm_num)
  have hR₃ : |10*Z 3*(A 1)^2*A 3|≤10*D^5 := by
    simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    calc
      _ ≤10*D*D^2*D := by gcongr <;> first | exact hZ 3 (by decide) | exact hA 1 (by decide) | exact hA 3 (by decide)
      _ = 10*D^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw 4 (by decide)) (by norm_num)
  have hR₄ : |10*Z 2*A 2*A 3|≤10*D^5 := by
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    calc
      _ ≤10*D*D*D := by gcongr <;> first | exact hZ 2 (by decide) | exact hA 2 (by decide) | exact hA 3 (by decide)
      _ = 10*D^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw 3 (by decide)) (by norm_num)
  have hR₅ : |5*Z 2*A 1*A 4|≤5*D^5 := by
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤5)]
    calc
      _ ≤5*D*D*D := by gcongr <;> first | exact hZ 2 (by decide) | exact hA 1 (by decide) | exact hA 4 (by decide)
      _ = 5*D^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw 3 (by decide)) (by norm_num)
  have hR : |s^4*R|≤50*D^5 := by
    have hPP : |R|≤50*D^5 := by
      dsimp only [R]
      have h12 := (abs_add_le _ _).trans (add_le_add hR₁ hR₂)
      have h123 := (abs_add_le _ _).trans (add_le_add h12 hR₃)
      have h1234 := (abs_add_le _ _).trans (add_le_add h123 hR₄)
      have h12345 := (abs_add_le _ _).trans (add_le_add h1234 hR₅)
      exact h12345.trans_eq (by ring)
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hs.trans (by norm_num)))).trans hPP
  have hEq : iteratedDeriv 5 (normalizedRealReturn G) x=s^4*T+s^4*R := by
    rw [real_normalized_fifth_formula hG hsn]
    dsimp only [s,T,R,A,Z,u₁,v₁]
    ring
  change |iteratedDeriv 5 (normalizedRealReturn G) x|≤_
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add hT hR)


private theorem fifth_old_interval_eq {f g : ℝ → ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (he : EqOn f g (Icc (-1:ℝ) 1)) :
    EqOn (iteratedDeriv 5 f) (iteratedDeriv 5 g) (Icc (-1:ℝ) 1) := by
  have hn : (5:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hc : IsClosed {x | iteratedDeriv 5 f x=iteratedDeriv 5 g x} :=
    isClosed_eq (hf.continuous_iteratedDeriv 5 hn) (hg.continuous_iteratedDeriv 5 hn)
  have hh : Ioo (-1:ℝ) 1 ⊆ {x | iteratedDeriv 5 f x=iteratedDeriv 5 g x} :=
    (he.mono Ioo_subset_Icc_self).iteratedDeriv_of_isOpen isOpen_Ioo 5
  have h := closure_minimal hh hc
  rwa [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at h

/-- A single absolute fifth-jet bound along the actual scaled local
prefix, with the input lifted from the certified actual time curve. -/
theorem LanfordBranchSetup.signed_family_top_fifth_at_scaled_time
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    ∃ β>0, ∃ J≥0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      let t := τ*((Real.sqrt lam)⁻¹)^n
      ∃ w : ℕ → oldSmoothEvenDirections, ∀ k≤n,
        EqOn (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) k t)
          (F+(w k).val) (Icc (-1:ℝ) 1) ∧
        oldDirectionJetNorm 4 (w k)≤(1:ℝ)/100 ∧
        ∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+(w k).val) x|≤J := by
  let I := Icc (-1:ℝ) 1
  let G := oddQuadraticConjugate F v Φ
  let r := (Real.sqrt lam)⁻¹
  obtain ⟨β₀,hβ₀,C,hC,hOrb⟩ := B.signed_family_stays_local_at_scaled_time HB hFix D hLam hP₀ hP
  obtain ⟨A,hA,hStep⟩ := B.real_nonlinear_top_fifth_bound HB
  obtain ⟨M,hM,hFifth⟩ := exists_finite_jet_bound B.branch.smoothF 5 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  obtain ⟨Z,h,Q,_,_,_,_,hQ,hEq,_,hRem⟩ := B.signed_family_completed_time_curve D 5
  let J₀ := ‖oldRealJetDense 5 h‖/2+Q
  have hJ₀ : 0≤J₀ := by dsimp [J₀]; positivity
  let J := max (M+J₀) (2*A)
  have hJ : 0≤J := (mul_nonneg (by norm_num) hA).trans (le_max_right _ _)
  have hC' : 0<C+1 := by linarith only [hC]
  let β := min 1 (min β₀ (Real.sqrt ((1/100)/(C+1))))
  have hβ : 0<β := lt_min one_pos (lt_min hβ₀ (Real.sqrt_pos.2 (div_pos (by norm_num) hC')))
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hr : 0<r := inv_pos.mpr (Real.sqrt_pos.2 hlam)
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀
    (by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hLam)
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr])
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    have hUnit : lam*r^2=1 := by
      dsimp only [r]
      rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp hEq
  refine ⟨β,hβ,J,hJ,?_⟩
  filter_upwards [hOrb,hPow.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))] with n hn hTiny
  intro τ hτ
  let t := τ*r^n
  have hT : |t|≤r^n := by
    change |τ*r^n|≤_
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr.le _)]
    exact mul_le_of_le_one_left (pow_nonneg hr.le _) (hτ.trans (min_le_left _ _))
  have hT1 : |t|≤1 := hT.trans (hTiny.le.trans (min_le_right _ _))
  have hTb : t∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hT.trans_lt (hTiny.trans_le (min_le_left _ _))
  obtain ⟨f₀,hf₀,hfEq⟩ := hδEq hTb
  obtain ⟨w,hw⟩ := hn τ (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτSq : τ^2≤(1/100)/(C+1) := by
    rw [←sq_abs τ,←Real.sq_sqrt (div_nonneg (by norm_num) hC'.le)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (hτ.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
  have hτB : C*τ^2≤(1:ℝ)/100 := by
    have hh := (le_div_iff₀ hC').1 hτSq
    nlinarith only [hh,sq_nonneg τ]
  have hSmall (k : ℕ) (hk : k≤n) : oldDirectionJetNorm 4 (w k)≤(1:ℝ)/100 := by
    have hh := mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam.le hk) (mul_nonneg hC (sq_nonneg t))
    have he : C*lam^n*t^2=C*τ^2 := by
      dsimp only [t]
      rw [mul_pow,show C*lam^n*(τ^2*(r^n)^2)=C*τ^2*(lam^n*(r^n)^2) by ring,hScale,mul_one]
    exact (hw k hk).2.1.trans (by linarith only [hh,he,hτB])
  have hfNorm : ‖oldRealJetDense 5 f₀‖≤J₀ := by
    rw [←hf₀]
    let H : OldRealFullJets 5 := oldRealJetDense 5 h
    let Y : OldRealFullJets 5 := Z t
    have h := norm_add_le (Y-(t^2/2) • H) ((t^2/2) • H)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
    have hhR : ‖Y-(t^2/2) • H‖ ≤ Q * |t|^3 := hRem t hT1
    have h₁ := hhR.trans (mul_le_of_le_one_right hQ
      (pow_le_one₀ (abs_nonneg t) hT1))
    have h₂ : t^2≤1 := by
      rw [←sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hT1
    have hh := mul_le_mul_of_nonneg_right h₂ (show 0≤‖H‖/2 by positivity)
    change ‖Y‖≤‖H‖/2+Q
    nlinarith only [h,h₁,hh]
  have hW₀ : EqOn (w 0).val f₀.val I := by
    intro x hx
    have hh := (hw 0 (Nat.zero_le n)).1 hx
    change normalizeCriticalValue (G t) x=F x+(w 0).val x at hh
    linarith only [hh,hfEq hx]
  have hwNorm₀ : oldDirectionJetNorm 5 (w 0)≤J₀ := by
    change ‖oldRealJetDense 5 (w 0)‖≤J₀
    rwa [oldRealJetDense_eq_of_eqOn 5 _ _ hW₀]
  have hInd (k : ℕ) (hk : k≤n) : ∀ x∈I, |iteratedDeriv 5 (F+(w k).val) x|≤J := by
    induction k with
    | zero =>
      intro x hx
      have h5 : (5:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
      rw [iteratedDeriv_add (B.branch.smoothF.of_le h5).contDiffAt ((w 0).property.1.of_le h5).contDiffAt]
      exact (abs_add_le _ _).trans ((add_le_add (hFifth 5 le_rfl x hx)
        ((oldDirectionJetNorm_bound 5 (w 0) 5 le_rfl x hx).trans hwNorm₀)).trans (le_max_left _ _))
    | succ k ih =>
      intro x hx
      have hk' : k≤n := Nat.le_of_succ_le hk
      let Gk := F+(w k).val
      have hε : oldDirectionJetNorm 4 (w k)∈Icc (0:ℝ) (1/100) :=
        ⟨oldDirectionJetNorm_nonneg _ _,hSmall k hk'⟩
      have hJ' := hStep (w k) (oldDirectionJetNorm 4 (w k)) hε J hJ
        (oldDirectionJetNorm_bound 4 (w k)) (ih hk') x hx
      have hGk : MapsTo Gk I I :=
        B.small_even_perturbation_maps_old (w k) ⟨hε.1,hε.2.trans (by norm_num)⟩
          ((oldDirectionJetNorm_bound 4 (w k)).weaken (by decide : 2≤4) le_rfl)
      have hScaleMap : MapsTo (fun z => Gk 1*z) I I := by
        intro z hz
        apply abs_le.mp
        rw [abs_mul]
        exact mul_le_one₀ (abs_le.mpr (hGk (by norm_num [I] : (1:ℝ)∈I))) (abs_nonneg _)
          (abs_le.mpr hz)
      have hR := normalizedRealReturn_eqOn_preserved (by norm_num [I] : (1:ℝ)∈I)
        hScaleMap hGk (hw k hk').1
      have hNext := (hw (k+1) hk).1
      unfold finiteNormalizedTimeReturn at hNext
      rw [iterate_succ_apply'] at hNext
      have hEq' : EqOn (normalizedRealReturn Gk) (F+(w (k+1)).val) I :=
        hR.symm.trans hNext
      have hh := fifth_old_interval_eq
        (normalized_return_smooth (B.branch.smoothF.add (w k).property.1))
        (B.branch.smoothF.add (w (k+1)).property.1) hEq' hx
      change iteratedDeriv 5 (normalizedRealReturn Gk) x=iteratedDeriv 5 (F+(w (k+1)).val) x at hh
      rw [←hh]
      exact hJ'.trans (by
        have hJ₂ : 2*A≤J := le_max_right _ _
        linarith only [hJ₂])
  exact ⟨w,fun k hk => ⟨(hw k hk).1,hSmall k hk,hInd k hk⟩⟩

#print axioms LanfordBranchSetup.signed_family_top_fifth_at_scaled_time

#print axioms LanfordBranchSetup.real_nonlinear_top_fifth_bound

#print axioms real_fifth_chain_rule
#print axioms real_normalized_fifth_formula

end
end FeigenbaumTangency
