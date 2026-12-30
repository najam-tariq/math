import NT.Analysis.CrackSupport.NearCutProfile

open Set Real

namespace MumfordShah
noncomputable section

/-- The constant-forcing solution on the central plateau gives a lower
barrier for the fitted derivative, with only nonnegative endpoint values
required of the derivative on this subinterval. -/
theorem plateau_slope_center {μ c r B : ℝ} (hμ : 0<μ) (hr : 0<r)
    {G Gd : ℝ → ℝ} {u : Piece} (hu : Fitted μ G u (c-r) (c+r))
    (hG : ∀ x ∈ Icc (c-r) (c+r), HasDerivAt G (Gd x) x)
    (hGB : ∀ x ∈ Icc (c-r) (c+r), B≤Gd x)
    (ha : 0≤u.d (c-r)) (hb : 0≤u.d (c+r)) :
    B*(1-1/cosh (μ*r)) ≤ u.d c := by
  let A := cosh (μ*r)
  let w (x : ℝ) := B-(B/A)*cosh (μ*(x-c))
  let d (x : ℝ) := -(B/A)*μ*sinh (μ*(x-c))
  let D (x : ℝ) := μ^2*(u.f x-G x)
  have hA : A≠0 := (cosh_pos _).ne'
  have hw (x : ℝ) : HasDerivAt w (d x) x := by
    have h := ((coshPiece (B/A) μ c).derivative x).const_sub B
    convert h using 1
    dsimp [d,coshPiece]
    ring
  have hd (x : ℝ) : HasDerivAt d (μ^2*(w x-B)) x := by
    have h := coshPiece_homogeneous (-(B/A)) μ c x
    convert h using 1
    dsimp [w,coshPiece]
    ring
  have hab : c-r<c+r := by linarith only [hr]
  have hV (x : ℝ) (hx : x ∈ Icc (c-r) (c+r)) : HasDerivAt u.d (D x) x :=
    hu x (uIcc_of_le hab.le ▸ hx)
  have hD (x : ℝ) (hx : x ∈ Icc (c-r) (c+r)) : HasDerivAt D (μ^2*(u.d x-Gd x)) x :=
    ((u.derivative x).sub (hG x hx)).const_mul _
  have ha' : w (c-r)=0 := by
    dsimp [w]
    rw [show μ*(c-r-c)=-(μ*r) by ring,cosh_neg,div_mul_cancel₀ _ hA,sub_self]
  have hb' : w (c+r)=0 := by
    dsimp [w]
    rw [show μ*(c+r-c)=μ*r by ring,div_mul_cancel₀ _ hA,sub_self]
  have h₂ (x : ℝ) (hx : x ∈ Icc (c-r) (c+r)) :
      HasDerivAt (fun t => D t-d t) (μ^2*((u.d x-w x)-(Gd x-B))) x := by
    convert (hD x hx).sub (hd x) using 1
    ring
  have hm := interval_ode_nonnegative hab (sq_pos_of_pos hμ)
    (fun t ht => (hV t ht).sub (hw t)) h₂ (fun t ht => sub_nonneg.mpr (hGB t ht))
    (Or.inl ⟨by change 0≤u.d (c-r)-w (c-r); rw [ha',sub_zero]; exact ha,
      by change 0≤u.d (c+r)-w (c+r); rw [hb',sub_zero]; exact hb⟩)
  have hc : c ∈ Icc (c-r) (c+r) := ⟨by linarith only [hr],by linarith only [hr]⟩
  have h := sub_nonneg.mp (hm c hc)
  change w c ≤ u.d c at h
  have he : w c=B*(1-1/cosh (μ*r)) := by
    dsimp [w,A]
    rw [sub_self,mul_zero,cosh_zero,mul_one]
    ring
  exact he ▸ h

def siteMu (j : ℕ) : ℝ := fidelity (dyadicScale (j+1))

theorem siteMu_pos (j : ℕ) : 0<siteMu j := by unfold siteMu fidelity dyadicScale; positivity

theorem dyadic_site_lower (j : ℕ) : (128:ℝ)≤dyadicScale (j+1) := by
  unfold dyadicScale
  calc
    _ = (2:ℝ)^7 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem siteEta_le_eighth (j : ℕ) : siteEta j≤1/8 := by
  let t := dyadicScale (j+1)
  have ht := dyadic_site_lower j
  have he : 8≤exp (t/4) := by linarith only [Real.add_one_le_exp (t/4),ht]
  change exp (-t/4) ≤ 1/8
  rw [show -t/4=-(t/4) by ring,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) he

theorem siteMu_radius (j : ℕ) : siteMu j*radius j=dyadicScale (j+1) := by
  rw [radius_eq]
  unfold siteMu fidelity
  field_simp [show dyadicScale (j+1)≠0 by unfold dyadicScale; positivity]

theorem central_plateau_slope (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (center j-radius j/2) (center j+radius j/2)) :
    slope x = 1-siteEta j^3+siteEta j := by
  have hp : |x-center j| ≤ radius j/2 :=
    abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hhalo : InHalo j x := hp.trans_lt (by linarith only [radius_pos j])
  have hρ : |(x-center j)/radius j| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (radius_pos j),div_le_iff₀ (radius_pos j)]
    linarith only [hp]
  rw [local_slope hhalo,slopeTerm,bump.one _ hρ,halo.one _ (hρ.trans (by norm_num))]
  ring

theorem site_plateau_barrier (j : ℕ) :
    1+siteEta j/2 ≤ (1-siteEta j^3+siteEta j)*(1-1/cosh (siteMu j*(radius j/2))) := by
  let e := siteEta j
  let m := 1-e^3+e
  let t := dyadicScale (j+1)
  have he := eta_pos j
  have hE := siteEta_le_eighth j
  have he₂ : e^2≤e/8 := by dsimp [e] at *; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hE)]
  have he₃ : e^3≤e/64 := by
    have h := mul_le_mul_of_nonneg_right he₂ (show 0≤e from he.le)
    nlinarith only [h,he₂]
  have hm : 0 ≤ m := by dsimp only [m]; nlinarith only [he₃,he.le]
  have hm' : m≤9/8 := by
    dsimp only [m]
    have h := pow_nonneg (show 0≤e from he.le) 3
    exact (show 1-e^3+e ≤ 9/8 by linarith only [h,hE])
  have hPhase : siteMu j*(radius j/2)=t/2 := by rw [← mul_div_assoc,siteMu_radius]
  have hExp : exp (-(t/2))=e^2 := by
    dsimp [e,siteEta,contrast,t]
    rw [pow_two,← exp_add]
    congr 1
    ring
  have hSech : 1/cosh (t/2) ≤ 2*e^2 := by
    have hK : exp (t/2)/2 ≤ cosh (t/2) := by
      rw [cosh_eq]
      linarith only [exp_pos (-(t/2))]
    have h := one_div_le_one_div_of_le (by positivity : 0<exp (t/2)/2) hK
    have hh : 1/(exp (t/2)/2)=2*e^2 := by
      rw [one_div_div,show 2/exp (t/2)=2*(exp (t/2))⁻¹ by ring,← exp_neg,hExp]
    exact (hh ▸ h)
  have hh := mul_le_mul_of_nonneg_left hSech hm
  have hh' := mul_le_mul_of_nonneg_right hm' (show 0≤2*e^2 by positivity)
  change 1+e/2 ≤ m*(1-1/cosh (siteMu j*(radius j/2)))
  rw [hPhase]
  dsimp only [m] at *
  nlinarith only [hh,hh',he₂,he₃,he.le]

theorem uncut_center_slope (j : ℕ) :
    1+siteEta j/2 ≤ (uncutRefit (siteMu j) j).d (center j) := by
  let μ := siteMu j
  let u := uncutRefit μ j
  let a := center j-radius j/2
  let b := center j+radius j/2
  have hr := radius_pos j
  have hab : a≤b := by dsimp [a,b]; linarith only [hr]
  have hsub : Icc a b ⊆ Icc (testLeft j) (testRight j) := by
    intro x hx
    unfold testLeft testRight
    dsimp [a,b] at hx
    exact ⟨by linarith only [hx.1,hr],by linarith only [hx.2,hr]⟩
  have hs := (baseDatum_twisted_bounds (siteMu_pos j) (test_left_lt_right j)).1
  have hu : Fitted μ baseDatum u a b := by
    intro x _
    exact twistedRefit_second_derivative μ (testLeft j) (testRight j) (testTwist j) x baseDatum_continuous_refit
  have hw := plateau_slope_center (siteMu_pos j) (by positivity : 0<radius j/2) hu
    (fun x _ => baseDatum_derivative x) (fun x hx => (central_plateau_slope j hx).ge)
    (hs a (hsub ⟨le_rfl,hab⟩)).1 (hs b (hsub ⟨hab,le_rfl⟩)).1
  exact (site_plateau_barrier j).trans hw


theorem tanh_lower_exp (x : ℝ) : 1-2*exp (-(2*x)) ≤ tanh x := by
  rw [tanh_eq,le_div_iff₀ (add_pos (exp_pos _) (exp_pos _))]
  have he : exp (-(2*x))*exp x=exp (-x) := by rw [← exp_add]; congr 1; ring
  nlinarith only [he,mul_nonneg (exp_pos (-(2*x))).le (exp_pos (-x)).le]

/-- At the literal scale, insertion at the center improves the no-cut
optimizer by at least the bump contrast divided by twice the fidelity. -/
theorem uncut_site_excess (j : ℕ) :
    testReferenceCost (siteMu_pos j) j + siteEta j/(2*siteMu j) ≤ uncutStripCost (siteMu j) j := by
  let μ := siteMu j
  let e := siteEta j
  let x := center j
  let t := dyadicScale (j+1)
  let T := testPeriod j
  let v := (uncutRefit μ j).d x
  let S := 2*tanh (μ*T/2)
  have hμ : 0<μ := siteMu_pos j
  have hx : x ∈ Icc (testLeft j) (testRight j) := by
    unfold testLeft testRight
    dsimp [x]
    exact ⟨by linarith only [radius_pos j],by linarith only [radius_pos j]⟩
  have he : 0<e := eta_pos j
  have he' : e≤1/8 := siteEta_le_eighth j
  have he₂ : e^2≤e/8 := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he')]
  have he₃ : e^3≤e/64 := by
    have h := mul_le_mul_of_nonneg_right he₂ he.le
    nlinarith only [h,he₂]
  have harg : μ*T/2=8*t := by
    dsimp [μ,T]
    rw [testPeriod_eq]
    have h := siteMu_radius j
    dsimp [t]
    linarith only [show siteMu j*(16*radius j)/2=8*(siteMu j*radius j) by ring,h]
  have hExp : exp (-(2*(μ*T/2))) ≤ e^2 := by
    rw [harg]
    have heq : e^2=exp (-(t/2)) := by
      dsimp [e,siteEta,contrast,t]
      rw [pow_two,← exp_add]
      congr 1
      ring
    rw [heq]
    have ht : 0<t := by dsimp [t,dyadicScale]; positivity
    exact Real.exp_le_exp.mpr (by linarith only [ht])
  have hS : 2*(1-2*e^2) ≤ S := by
    have h := tanh_lower_exp (μ*T/2)
    dsimp [S]
    linarith only [h,hExp]
  have hv : 1+e/2 ≤ v := uncut_center_slope j
  have hv' : 1+e ≤ v^2 := by
    have hv₀ : 0≤1+e/2 := by linarith only [he]
    have h := pow_le_pow_left₀ hv₀ hv 2
    nlinarith only [h,sq_nonneg e]
  have hprod : (1+e)*(2*(1-2*e^2)) ≤ v^2*S := by
    exact mul_le_mul hv' hS (by nlinarith only [he',he₂]) (sq_nonneg _)
  have hnum : 2+e/2 ≤ v^2*S := by
    have hh : 2+e/2 ≤ (1+e)*(2*(1-2*e^2)) := by nlinarith only [he₂,he₃,he.le]
    exact hh.trans hprod
  let c : Fin 1 → ℝ := fun _ => x
  let p : StripTrialChoice j := some ⟨0,⟨c,⟨mem_pi.mpr (fun _ _ => hx),fun _ _ _ => le_rfl⟩⟩⟩
  have hM := (testReference_spec hμ j).2 p
  change testReferenceCost hμ j ≤ orderedStripCost μ j 0 c at hM
  rw [orderedStripCost_single] at hM
  obtain ⟨hG,_⟩ := first_physical_cut_exact hμ j hx
  have hh : (2+e/2)/μ ≤ v^2*S/μ := div_le_div_of_nonneg_right hnum hμ.le
  change uncutStripCost μ j - refitIntervalCost μ (liftedTrial j) (x,x+T) = v^2*S/μ at hG
  have hs : (2+e/2)/μ=(2/μ)+e/(2*μ) := by ring
  rw [hs] at hh
  change testReferenceCost hμ j+e/(2*μ) ≤ uncutStripCost μ j
  change testReferenceCost hμ j ≤ refitIntervalCost μ (liftedTrial j) (x,x+T)+2/μ at hM
  linarith only [hM,hG,hh]

theorem near_site_trial_nonempty (j : ℕ) (p : StripTrialChoice j) {κ : ℝ}
    (hκ : κ<siteEta j/(2*siteMu j))
    (hnear : stripTrialCost (siteMu j) j p ≤ testReferenceCost (siteMu_pos j) j+κ) :
    p ≠ none := by
  rintro rfl
  change uncutStripCost (siteMu j) j ≤ testReferenceCost (siteMu_pos j) j+κ at hnear
  linarith only [uncut_site_excess j,hκ,hnear]

def plateauCenter (j : ℕ) (shift : Bool) : ℝ :=
  if shift then center j+testPeriod j else center j

theorem lifted_central_plateau_slope (j : ℕ) (shift : Bool) {x : ℝ}
    (hx : x ∈ Icc (plateauCenter j shift-radius j/2) (plateauCenter j shift+radius j/2)) :
    liftedSlope j x = 1-siteEta j^3+siteEta j := by
  have hsub : Icc (center j-radius j/2) (center j+radius j/2) ⊆
      Icc (testLeft j) (testRight j) := by
    intro t ht
    unfold testLeft testRight
    exact ⟨by linarith only [ht.1,radius_pos j],by linarith only [ht.2,radius_pos j]⟩
  cases shift with
  | false =>
    have h := hsub hx
    rw [liftedSlope,if_pos h.2,central_plateau_slope j hx]
  | true =>
    let y := x-testPeriod j
    change x ∈ Icc (center j+testPeriod j-radius j/2) (center j+testPeriod j+radius j/2) at hx
    have hy : y ∈ Icc (center j-radius j/2) (center j+radius j/2) :=
      ⟨by dsimp [y]; linarith only [hx.1],by dsimp [y]; linarith only [hx.2]⟩
    have h := (lifted_datum_shift j (hsub hy)).2
    dsimp only [y] at h
    rw [sub_add_cancel] at h
    rw [h,central_plateau_slope j hy]

/-- If a single fitted segment covers the plateau, insertion at its center
has enough gain to leave at least η/(2 μ) after charging the new cut. This
also applies to the translated plateau in a wrapped segment. -/
theorem plateau_center_insertion_gain (j : ℕ) (shift : Bool) {a b : ℝ}
    (hcover : Icc (plateauCenter j shift-radius j/2) (plateauCenter j shift+radius j/2) ⊆ Icc a b) :
    let x := plateauCenter j shift
    let μ := siteMu j
    let W := refitIntervalCost μ (liftedTrial j)
    siteEta j/(2*μ) ≤ W (a,b)-W (a,x)-W (x,b)-2/μ := by
  dsimp only
  let r := radius j/2
  let x := plateauCenter j shift
  let μ := siteMu j
  let e := siteEta j
  let G := liftedTrial j
  let u := middleRefit μ j a b
  have hr : 0<r := div_pos (radius_pos j) (by norm_num)
  have hh : x-r ≤ x+r := by linarith only [hr]
  have hL := hcover (show x-r ∈ Icc (x-r) (x+r) from ⟨le_rfl,hh⟩)
  have hR := hcover (show x+r ∈ Icc (x-r) (x+r) from ⟨hh,le_rfl⟩)
  have ha : a<x := by linarith only [hL.1,hr]
  have hb : x<b := by linarith only [hR.2,hr]
  have hu : Fitted μ G.f u (x-r) (x+r) := by
    intro t ht
    rw [uIcc_of_le hh] at ht
    have hz := hcover ht
    exact neumannRefit_fitted μ a b G.continuous t (uIcc_of_le (ha.trans hb).le ▸ hz)
  have hSl := middleRefit_slope_bounds (siteMu_pos j) (ha.trans hb) j
  have hv := (site_plateau_barrier j).trans (plateau_slope_center (siteMu_pos j) hr hu
    (fun t _ => G.derivative t) (fun t ht => (lifted_central_plateau_slope j shift ht).ge)
    (hSl _ hL).1 (hSl _ hR).1)
  let S := cothR (μ*(x-a))+cothR (μ*(b-x))
  have hS : 2≤S := by
    have h₁ := one_lt_cothR (mul_pos (siteMu_pos j) (sub_pos.mpr ha))
    have h₂ := one_lt_cothR (mul_pos (siteMu_pos j) (sub_pos.mpr hb))
    dsimp only [S]
    linarith only [h₁,h₂]
  have hE : 0 < e := eta_pos j
  have hv₀ : 0 ≤ 1+e/2 := by linarith only [hE]
  change 1+e/2 ≤ u.d x at hv
  have hnum : 2+e/2 ≤ (u.d x)^2*S := by
    have h₁ := pow_le_pow_left₀ hv₀ hv 2
    have h₂ := mul_le_mul h₁ hS (by norm_num : (0:ℝ)≤2) (sq_nonneg (u.d x))
    nlinarith only [h₂,sq_nonneg e,hE]
  have hval := div_le_div_of_nonneg_right hnum (siteMu_pos j).le
  have hAlg : (2+e/2)/μ=2/μ+e/(2*μ) := by ring
  rw [hAlg] at hval
  have hs := (neumannRefit_insert_exact (siteMu_pos j) ha hb G).1
  change _ = (u.d x)^2*S/μ at hs
  linarith only [hs,hval]

#print axioms plateau_center_insertion_gain
#print axioms uncut_site_excess
#print axioms plateau_slope_center
#print axioms uncut_center_slope

end
end MumfordShah
