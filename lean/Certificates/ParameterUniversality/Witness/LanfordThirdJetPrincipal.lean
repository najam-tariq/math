import Witness.LanfordNonlinearJetRecurrence

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Principal third derivative of the real linearized normalized return. -/
def realReturnThirdPrincipal (F h : ℝ→ℝ) (x : ℝ) : ℝ :=
  let U := fun y => F 1*y
  let V := F ∘ U
  (F 1)⁻¹*((deriv V x)^3*iteratedDeriv 3 h (V x)+
    deriv F (V x)*(deriv U x)^3*iteratedDeriv 3 h (U x))

private theorem realReturnThirdPrincipal_smooth {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) :
    ContDiff ℝ shapeSmoothOrder (realReturnThirdPrincipal F h) := by
  let U := fun x : ℝ => F 1*x
  let V := F ∘ U
  have hU : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV : ContDiff ℝ shapeSmoothOrder V := hF.comp hU
  have hUd := (contDiff_infty_iff_deriv.mp hU).2
  have hVd := (contDiff_infty_iff_deriv.mp hV).2
  have hA := ((contDiff_infty_iff_deriv.mp hF).2).comp hV
  have hD := smooth_real_iteratedDeriv hh 3
  exact contDiff_const.mul (((hVd.pow 3).mul (hD.comp hV)).add
    ((hA.mul (hUd.pow 3)).mul (hD.comp hU)))

private theorem realReturnThirdPrincipal_odd {F h : ℝ→ℝ}
    (hF : Function.Even F) (hh : Function.Even h) :
    Function.Odd (realReturnThirdPrincipal F h) := by
  let U := fun x : ℝ => F 1*x
  let V := F ∘ U
  have hU (x : ℝ) : U (-x)= -U x := by dsimp [U]; rw [mul_neg]
  have hV : Function.Even V := by
    intro x
    change F (U (-x))=F (U x)
    rw [hU,hF]
  have hUD (x : ℝ) : deriv U x=F 1 := by
    simpa only [U,id_eq,mul_one] using (((hasDerivAt_id x).const_mul (F 1)).deriv)
  have hD : Function.Odd (iteratedDeriv 3 h) := by
    intro x
    simpa only [show (-1:ℝ)^3= -1 by norm_num,neg_one_mul] using real_even_jet_at_neg hh 3 x
  intro x
  change (F 1)⁻¹*((deriv V (-x))^3*iteratedDeriv 3 h (V (-x))+
      deriv F (V (-x))*(deriv U (-x))^3*iteratedDeriv 3 h (U (-x)))=
    -((F 1)⁻¹*((deriv V x)^3*iteratedDeriv 3 h (V x)+
      deriv F (V x)*(deriv U x)^3*iteratedDeriv 3 h (U x)))
  rw [even_derivative_odd hV,hV,hUD,hUD,hU,hD]
  ring

private theorem realReturnThirdPrincipal_add (F : ℝ→ℝ) {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g) :
    realReturnThirdPrincipal F (f+g)=realReturnThirdPrincipal F f+realReturnThirdPrincipal F g := by
  have h3 : (↑(3:ℕ):WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have h (x : ℝ) : iteratedDeriv 3 (f+g) x=iteratedDeriv 3 f x+iteratedDeriv 3 g x :=
    iteratedDeriv_add (hf.of_le h3).contDiffAt (hg.of_le h3).contDiffAt
  funext x
  simp only [realReturnThirdPrincipal,Pi.add_apply,h]
  ring

private theorem realReturnThirdPrincipal_smul (F : ℝ→ℝ) (r : ℝ) (f : ℝ→ℝ) :
    realReturnThirdPrincipal F (r • f)=r • realReturnThirdPrincipal F f := by
  have h (x : ℝ) : iteratedDeriv 3 (r • f) x=r*iteratedDeriv 3 f x :=
    iteratedDeriv_const_mul_field r f
  funext x
  simp only [realReturnThirdPrincipal,Pi.smul_apply,smul_eq_mul,h]
  ring

/-- Reconstruct only the principal third derivative, integrating from the tip. -/
def realThirdPrincipalOnDirections {F : ℝ→ℝ} (hF : ContDiff ℝ shapeSmoothOrder F)
    (hEven : Function.Even F) : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections where
  toFun h := ⟨realFlatPrimitive 3 (realReturnThirdPrincipal F h.val),
    realFlatPrimitive_smooth 3 (realReturnThirdPrincipal_smooth hF h.property.1),
    integrateFromTip_odd_to_even (integrateFromTip_even_to_odd
      (integrateFromTip_odd_to_even (realReturnThirdPrincipal_odd hEven h.property.2.1))),
    realFlatPrimitive_succ_at_tip 2 _⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    change realFlatPrimitive 3 (realReturnThirdPrincipal F (f.val+g.val)) =
      realFlatPrimitive 3 (realReturnThirdPrincipal F f.val)+
        realFlatPrimitive 3 (realReturnThirdPrincipal F g.val)
    rw [realReturnThirdPrincipal_add F f.property.1 g.property.1]
    exact realFlatPrimitive_add 3 (realReturnThirdPrincipal_smooth hF f.property.1)
      (realReturnThirdPrincipal_smooth hF g.property.1)
  map_smul' := by
    intro r f
    apply Subtype.ext
    change realFlatPrimitive 3 (realReturnThirdPrincipal F (r • f.val))=
      r • realFlatPrimitive 3 (realReturnThirdPrincipal F f.val)
    rw [realReturnThirdPrincipal_smul,realFlatPrimitive_smul]

/-- This bound for the principal third block is strictly below the expanding
eigenvalue. The full third-jet operator need not be contractive. -/
theorem LanfordBranchSetup.real_third_principal_bound
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U₀ : ℝ→ℝ} {a q : ℝ} (B : LanfordBranchSetup u ν F a ψ W U₀ q)
    (HB : LanfordCoefficientEnclosure u ν) :
    ∀ (h : ℝ→ℝ) (E : ℝ), 0≤E → FiniteJetBound 3 h (Icc (-1:ℝ) 1) E →
      ∀ x∈Icc (-1:ℝ) 1, |realReturnThirdPrincipal F h x|≤((6:ℝ)/5)*E := by
  let I := Icc (-1:ℝ) 1
  let s := F 1
  let U := fun x : ℝ => s*x
  let V := F ∘ U
  have hF := B.branch.smoothF
  have hUs : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hsa : |s|=a := by rw [show s=F 1 from rfl,B.branch.right_endpoint,abs_neg,abs_of_pos B.branch.scale_pos]
  have hs : |s|≤(2:ℝ)/5 := hsa ▸ B.scale_interval.2.le
  have hsi : |s⁻¹|≤(1000:ℝ)/399 := by
    rw [abs_inv,hsa]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<399/1000) B.scale_interval.1.le).trans (by norm_num)
  have hUa (x : ℝ) (hx : x∈I) : |U x|≤(2:ℝ)/5 := by
    change |s*x|≤_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hs
  have hUI : MapsTo U I I := B.real_tangent_inner_maps.1
  have hVI : MapsTo V I I := B.real_tangent_inner_maps.2
  have hUd (x : ℝ) : deriv U x=s := by
    simpa only [U,id_eq,mul_one] using ((hasDerivAt_id x).const_mul s).deriv
  have hVd (x : ℝ) (hx : x∈I) : |deriv V x|≤(3:ℝ)/5 := by
    rw [show deriv V x=deriv F (U x)*deriv U x from
      deriv_comp x (hF.differentiable (by simp [shapeSmoothOrder]) (U x))
        (hUs.differentiable (by simp [shapeSmoothOrder]) x),hUd,abs_mul]
    have ha := (B.slope_abs_upper HB (abs_le.mpr (hUI hx))).trans
      (mul_le_mul_of_nonneg_left (hUa x hx) (by norm_num))
    exact (mul_le_mul ha hs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  intro h E hE h3 x hx
  have hA : |deriv F (V x)|≤(37:ℝ)/10 :=
    (B.slope_abs_upper HB (abs_le.mpr (hVI hx))).trans
      (mul_le_of_le_one_right (by norm_num) (abs_le.mpr (hVI hx)))
  have hX : |(deriv V x)^3*iteratedDeriv 3 h (V x)|≤((3:ℝ)/5)^3*E := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hVd x hx) _) (h3 3 le_rfl _ (hVI hx))
      (abs_nonneg _) (by norm_num)
  have hY : |deriv F (V x)*(deriv U x)^3*iteratedDeriv 3 h (U x)|≤((37:ℝ)/10)*((2:ℝ)/5)^3*E := by
    rw [abs_mul,abs_mul,abs_pow,hUd]
    exact mul_le_mul (mul_le_mul hA (pow_le_pow_left₀ (abs_nonneg _) hs 3)
      (pow_nonneg (abs_nonneg _) _) (by norm_num)) (h3 3 le_rfl _ (hUI hx))
      (abs_nonneg _) (by norm_num)
  change |s⁻¹*((deriv V x)^3*iteratedDeriv 3 h (V x)+
    deriv F (V x)*(deriv U x)^3*iteratedDeriv 3 h (U x))|≤_
  rw [abs_mul]
  exact (mul_le_mul hsi ((abs_add_le _ _).trans (add_le_add hX hY)) (abs_nonneg _) (by norm_num)).trans
    (by nlinarith only [hE])

/-- Differentiating the third principal term produces the fourth principal
term plus only weighted evaluations of the third derivative. -/
private theorem third_principal_deriv_formula {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) (x : ℝ) :
    let U := fun y => F 1*y
    let V := F ∘ U
    let c := fun y => (deriv V y)^3
    let d := fun y => deriv F (V y)*(deriv U y)^3
    deriv (realReturnThirdPrincipal F h) x - realReturnFourthPrincipal F h x =
      (F 1)⁻¹*(deriv c x*iteratedDeriv 3 h (V x)+deriv d x*iteratedDeriv 3 h (U x)) := by
  let U := fun y : ℝ => F 1*y
  let V := F ∘ U
  let c := fun y => (deriv V y)^3
  let d := fun y => deriv F (V y)*(deriv U y)^3
  have hU : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV : ContDiff ℝ shapeSmoothOrder V := hF.comp hU
  have hc : ContDiff ℝ shapeSmoothOrder c := ((contDiff_infty_iff_deriv.mp hV).2).pow 3
  have hd : ContDiff ℝ shapeSmoothOrder d :=
    (((contDiff_infty_iff_deriv.mp hF).2).comp hV).mul (((contDiff_infty_iff_deriv.mp hU).2).pow 3)
  have hD (y : ℝ) : HasDerivAt (iteratedDeriv 3 h) (iteratedDeriv 4 h y) y := by
    have he : iteratedDeriv 4 h y=deriv (iteratedDeriv 3 h) y := by
      change iteratedDeriv (3+1) h y=_
      rw [iteratedDeriv_succ]
    rw [he]
    exact ((smooth_real_iteratedDeriv hh 3).differentiable (by simp [shapeSmoothOrder]) y).hasDerivAt
  have hCv := (hD (V x)).comp x ((hV.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt)
  have hDu := (hD (U x)).comp x ((hU.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt)
  have hA := ((hc.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt.mul hCv)
  have hB := ((hd.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt.mul hDu)
  have hAB := ((hA.add hB).const_mul (F 1)⁻¹).deriv
  change deriv (fun y => (F 1)⁻¹*((c*(iteratedDeriv 3 h ∘ V)) y+
      (d*(iteratedDeriv 3 h ∘ U)) y)) x-
    (F 1)⁻¹*((deriv V x)^4*iteratedDeriv 4 h (V x)+
      deriv F (V x)*(deriv U x)^4*iteratedDeriv 4 h (U x))=
      (F 1)⁻¹*(deriv c x*iteratedDeriv 3 h (V x)+deriv d x*iteratedDeriv 3 h (U x))
  simp only [Pi.add_apply] at hAB
  rw [hAB]
  simp only [c,d,Function.comp_apply]
  ring

theorem LanfordBranchSetup.real_third_principal_deriv_error
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U₀ : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U₀ q) :
    ∃ C≥0, ∀ (h : ℝ→ℝ), ContDiff ℝ shapeSmoothOrder h →
      ∀ E≥0, FiniteJetBound 3 h (Icc (-1:ℝ) 1) E →
        ∀ x∈Icc (-1:ℝ) 1, |deriv (realReturnThirdPrincipal F h) x-
          realReturnFourthPrincipal F h x|≤C*E := by
  let I := Icc (-1:ℝ) 1
  let U := fun y : ℝ => F 1*y
  let V := F ∘ U
  let c := fun y => (deriv V y)^3
  let d := fun y => deriv F (V y)*(deriv U y)^3
  have hF := B.branch.smoothF
  have hU : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV : ContDiff ℝ shapeSmoothOrder V := hF.comp hU
  have hc : ContDiff ℝ shapeSmoothOrder c := ((contDiff_infty_iff_deriv.mp hV).2).pow 3
  have hd : ContDiff ℝ shapeSmoothOrder d :=
    (((contDiff_infty_iff_deriv.mp hF).2).comp hV).mul (((contDiff_infty_iff_deriv.mp hU).2).pow 3)
  obtain ⟨C,hC,hBc⟩ := exists_finite_jet_bound (contDiff_infty_iff_deriv.mp hc).2 0
    (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  obtain ⟨D,hD,hBd⟩ := exists_finite_jet_bound (contDiff_infty_iff_deriv.mp hd).2 0
    (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  refine ⟨|(F 1)⁻¹| * (C+D),mul_nonneg (abs_nonneg _) (by linarith only [hC,hD]),?_⟩
  intro h hh E hE h3 x hx
  have hf := third_principal_deriv_formula hF hh x
  change deriv (realReturnThirdPrincipal F h) x-realReturnFourthPrincipal F h x =
    (F 1)⁻¹*(deriv c x*iteratedDeriv 3 h (V x)+deriv d x*iteratedDeriv 3 h (U x)) at hf
  rw [hf,abs_mul]
  have hC' : |deriv c x|≤C := by simpa only [iteratedDeriv_zero] using hBc 0 le_rfl x hx
  have hD' : |deriv d x|≤D := by simpa only [iteratedDeriv_zero] using hBd 0 le_rfl x hx
  have hX : |deriv c x*iteratedDeriv 3 h (V x)|≤C*E := by
    rw [abs_mul]
    exact mul_le_mul hC' (h3 3 le_rfl _ (B.real_tangent_inner_maps.2 hx))
      (abs_nonneg _) (by linarith only [hC])
  have hY : |deriv d x*iteratedDeriv 3 h (U x)|≤D*E := by
    rw [abs_mul]
    exact mul_le_mul hD' (h3 3 le_rfl _ (B.real_tangent_inner_maps.1 hx))
      (abs_nonneg _) (by linarith only [hD])
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hX hY))
    (abs_nonneg _)).trans_eq (by ring)

theorem LanfordBranchSetup.real_third_principal_direction_bound
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (h : oldSmoothEvenDirections) :
    oldDirectionJetNorm 3 (realThirdPrincipalOnDirections B.branch.smoothF B.chart.evenF h)
      ≤ ((6:ℝ)/5)*oldDirectionJetNorm 3 h := by
  let Q := realThirdPrincipalOnDirections B.branch.smoothF B.chart.evenF
  let E := oldDirectionJetNorm 3 h
  have hE : 0≤E := oldDirectionJetNorm_nonneg _ _
  apply (oldRealFullJet_norm_iff 3 (Q h).val (Q h).property.1 (by positivity)).2
  exact realFlatPrimitive_jet_bound 3
    (realReturnThirdPrincipal_smooth B.branch.smoothF h.property.1) (by positivity)
    (B.real_third_principal_bound HB h.val E hE (oldDirectionJetNorm_bound 3 h))

/-- The complementary third-jet block gains one derivative. Its fourth
derivative is controlled since the derivatives of the two principal blocks
differ by lower terms. -/
theorem LanfordBranchSetup.real_third_remainder_gains_jet
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν) :
    let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
      B.branch.critical_value B.real_scale_ne_zero
    let Q := realThirdPrincipalOnDirections B.branch.smoothF B.chart.evenF
    ∃ C≥0, ∀ h : oldSmoothEvenDirections,
      oldDirectionJetNorm 4 ((A-Q) h) ≤ C*oldDirectionJetNorm 3 h := by
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero
  let Q := realThirdPrincipalOnDirections B.branch.smoothF B.chart.evenF
  obtain ⟨C₁,hC₁,hA⟩ := B.normalized_return_fourth_order_split HB
  obtain ⟨C₂,hC₂,hQ⟩ := B.real_third_principal_deriv_error
  obtain ⟨C₃,hC₃,hAg⟩ := normalizedRealTangent_oldJet_bound B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero B.real_tangent_inner_maps.1 B.real_tangent_inner_maps.2 3
  let C := max (C₁+C₂) (C₃+6/5)
  have hC : 0≤C := (add_nonneg hC₁ hC₂).trans (le_max_left _ _)
  refine ⟨C,hC,fun h => ?_⟩
  let E := oldDirectionJetNorm 3 h
  let J := oldDirectionJetNorm 4 h
  have hE : 0≤E := oldDirectionJetNorm_nonneg _ _
  have hJ : 0≤J := oldDirectionJetNorm_nonneg _ _
  let f := (A h).val
  let P := realReturnThirdPrincipal F h.val
  let g := (Q h).val
  have hf : ContDiff ℝ shapeSmoothOrder f := (A h).property.1
  have hg : ContDiff ℝ shapeSmoothOrder g := (Q h).property.1
  have hA3 : FiniteJetBound 3 f (Icc (-1:ℝ) 1) (C₃*E) :=
    (oldDirectionJetNorm_bound 3 (A h)).weaken le_rfl (hAg h)
  have hQ3 : FiniteJetBound 3 g (Icc (-1:ℝ) 1) ((6:ℝ)/5*E) :=
    (oldDirectionJetNorm_bound 3 (Q h)).weaken le_rfl (B.real_third_principal_direction_bound HB h)
  have hDiff : FiniteJetBound 3 (f-g) (Icc (-1:ℝ) 1) ((C₃+6/5)*E) :=
    (FiniteJetBound.sub hf hg hA3 hQ3).weaken le_rfl (le_of_eq (by ring))
  have hG4 : iteratedDeriv 4 g = deriv P := by
    change iteratedDeriv 4 (realFlatPrimitive 3 P)=_
    rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,
      realFlatPrimitive_iteratedDeriv 3 3 le_rfl
        (realReturnThirdPrincipal_smooth B.branch.smoothF h.property.1)]
    rfl
  apply (oldRealFullJet_norm_iff 4 ((A-Q) h).val ((A-Q) h).property.1 (mul_nonneg hC hE)).2
  intro j hj x hx
  change |iteratedDeriv j (f-g) x|≤C*E
  by_cases hl : j≤3
  · exact (hDiff j hl x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
  · have he : j=4 := by omega
    subst j
    have h4 : (4:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_sub (hf.of_le h4).contDiffAt (hg.of_le h4).contDiffAt,hG4]
    let W := realReturnFourthPrincipal F h.val x
    have hWeak : |iteratedDeriv 4 f x-W|≤C₁*E :=
      (hA h.val h.property.1 E hE J hJ (oldDirectionJetNorm_bound 3 h)
        (fun x hx => oldDirectionJetNorm_bound 4 h 4 le_rfl x hx) x hx).2
    have hPQ : |deriv P x-W|≤C₂*E :=
      hQ h.val h.property.1 E hE (oldDirectionJetNorm_bound 3 h) x hx
    rw [show iteratedDeriv 4 f x-deriv P x=(iteratedDeriv 4 f x-W)-(deriv P x-W) by ring]
    exact ((abs_sub _ _).trans (add_le_add hWeak hPQ)).trans
      (by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE)

#print axioms LanfordBranchSetup.real_third_principal_bound
#print axioms LanfordBranchSetup.real_third_principal_deriv_error
#print axioms LanfordBranchSetup.real_third_remainder_gains_jet
end
end FeigenbaumTangency
