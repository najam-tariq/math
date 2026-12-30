import Witness.LanfordTwoInputComposition
import Witness.LanfordTwoInputNormalize
import Witness.LanfordWeakNonlinearJet
import Witness.LanfordNonlinearJetRecurrence

namespace FeigenbaumTangency
open Set Function
noncomputable section

private theorem zeroJetBound (j : ℕ) (I : Set ℝ) {M : ℝ} (hM : 0≤M) :
    FiniteJetBound j (0:ℝ → ℝ) I M := by
  intro k hk x hx
  simpa only [iteratedDeriv_const_zero,abs_zero] using hM

/-- A real normalized return has a mixed size/separation remainder
at the common certified base, in the finite spatial jet norms.
Only one extra spatial jet of the perturbation and pair difference
is needed (and two jets for the invariant interval). -/
theorem LanfordBranchSetup.real_return_two_input_remainder
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (n : ℕ) :
    ∃ ε>0, ∃ K≥0, ∀ (h₁ h₂ : oldSmoothEvenDirections) (E δ : ℝ),
      E∈Icc (0:ℝ) ε → 0≤δ →
      FiniteJetBound (max 2 (n+1)) h₁.val (Icc (-1:ℝ) 1) E →
      FiniteJetBound (max 2 (n+1)) h₂.val (Icc (-1:ℝ) 1) E →
      FiniteJetBound (n+1) (h₂.val-h₁.val) (Icc (-1:ℝ) 1) δ →
      FiniteJetBound n (fun x => normalizedRealReturn (F+h₂.val) x -
        normalizedRealReturn (F+h₁.val) x - normalizedRealReturnTangent F (h₂.val-h₁.val) x)
        (Icc (-1:ℝ) 1) (K*E*δ) := by
  let I := Icc (-1:ℝ) 1
  let s := F 1
  let U₀ := fun x : ℝ => s*x
  let V₀ := F ∘ U₀
  let W₀ := F ∘ V₀
  have hF := B.branch.smoothF
  have hF' := (contDiff_infty_iff_deriv.mp hF).2
  have hU₀ : ContDiff ℝ shapeSmoothOrder U₀ := contDiff_const.mul contDiff_id
  have hV₀ := hF.comp hU₀
  have hW₀ := hF.comp hV₀
  have hI : IsCompact I := isCompact_Icc
  have hIc : Convex ℝ I := convex_Icc _ _
  have hUmap : MapsTo U₀ I I := B.real_tangent_inner_maps.1
  have hVmap : MapsTo V₀ I I := B.real_tangent_inner_maps.2
  obtain ⟨C₁,hC₁,hComp₁⟩ :=
    exists_finiteJet_comp_two_input_bound n hF hU₀ hI hI hIc hUmap
  obtain ⟨C₂,hC₂,hComp₂⟩ :=
    exists_finiteJet_comp_two_input_bound n hF hV₀ hI hI hIc hVmap
  obtain ⟨M,hM,hBase⟩ := exists_finite_jet_bound hW₀ n hI
  obtain ⟨P,hP,hSlope⟩ := exists_finite_jet_bound (hF'.comp hV₀) n hI
  have hC₁0 : 0≤C₁ := zero_le_one.trans hC₁
  have hC₂0 : 0≤C₂ := zero_le_one.trans hC₂
  have hM0 : 0≤M := zero_le_one.trans hM
  have hP0 : 0≤P := zero_le_one.trans hP
  have hC₁p : 0<C₁ := zero_lt_one.trans_le hC₁
  let C := C₂*C₁^2+(2:ℝ)^n*P*C₁
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨min (1/10) C₁⁻¹,lt_min (by norm_num) (inv_pos.mpr hC₁p),
    4*C+32*(C₂*C₁)+128*M,by positivity,?_⟩
  intro h₁ h₂ E δ hE hδ h₁J h₂J hΔJ
  let d₁ := h₁.val 1
  let d₂ := h₂.val 1
  let G₁ := F+h₁.val
  let G₂ := F+h₂.val
  let U₁ := fun x : ℝ => (s+d₁)*x
  let U₂ := fun x : ℝ => (s+d₂)*x
  let V₁ := G₁ ∘ U₁
  let V₂ := G₂ ∘ U₂
  let W₁ := G₁ ∘ V₁
  let W₂ := G₂ ∘ V₂
  let h := h₂.val-h₁.val
  have hE₁₀ : E≤(1:ℝ)/10 := hE.2.trans (min_le_left _ _)
  have hE₁ : E≤1 := hE₁₀.trans (by norm_num)
  have hEC : C₁*E≤1 := by
    simpa only [mul_inv_cancel₀ hC₁p.ne'] using
      mul_le_mul_of_nonneg_left (hE.2.trans (min_le_right _ _)) hC₁0
  have hEE : E≤C₁*E := by simpa using mul_le_mul_of_nonneg_right hC₁ hE.1
  have hδδ : δ≤C₁*δ := by simpa using mul_le_mul_of_nonneg_right hC₁ hδ
  have hh₁ := h₁.property.1
  have hh₂ := h₂.property.1
  have hh := hh₂.sub hh₁
  have hG₁ := hF.add hh₁
  have hG₂ := hF.add hh₂
  have hU₁ : ContDiff ℝ shapeSmoothOrder U₁ := contDiff_const.mul contDiff_id
  have hU₂ : ContDiff ℝ shapeSmoothOrder U₂ := contDiff_const.mul contDiff_id
  have hV₁ := hG₁.comp hU₁
  have hV₂ := hG₂.comp hU₂
  have hW₁ := hG₁.comp hV₁
  have hW₂ := hG₂.comp hV₂
  have hI1 : (1:ℝ)∈I := by norm_num [I]
  have hd₁ : |d₁|≤E := by
    simpa only [d₁,iteratedDeriv_zero] using h₁J 0 (Nat.zero_le _) 1 hI1
  have hd₂ : |d₂|≤E := by
    simpa only [d₂,iteratedDeriv_zero] using h₂J 0 (Nat.zero_le _) 1 hI1
  have hdΔ : |d₂-d₁|≤δ := by
    simpa only [d₁,d₂,iteratedDeriv_zero,Pi.sub_apply] using hΔJ 0 (Nat.zero_le _) 1 hI1
  have hsEq : s= -a := B.branch.right_endpoint
  have hsLower : (1:ℝ)/4< |s| := by
    rw [hsEq,abs_neg,abs_of_pos B.branch.scale_pos]
    linarith only [B.scale_interval.1]
  have hsUpper : |s|≤(2:ℝ)/5 := by
    rw [hsEq,abs_neg,abs_of_pos B.branch.scale_pos]
    exact B.scale_interval.2.le
  have hNearScale (d : ℝ) (hd : |d|≤E) : (1:ℝ)/4< |s+d| ∧ |s+d|≤1 := by
    have hh := (abs_le.mp hd).2
    have hhNeg : s+d<0 := by rw [hsEq]; linarith only [B.scale_interval.1,hE₁₀,hh]
    constructor
    · rw [abs_of_neg hhNeg,hsEq]
      linarith only [B.scale_interval.1,hE₁₀,hh]
    · exact (abs_add_le _ _).trans (by linarith only [hsUpper,hd,hE₁₀])
  have hs₁ := hNearScale d₁ hd₁
  have hs₂ := hNearScale d₂ hd₂
  have hInv {x : ℝ} (hx : (1:ℝ)/4< |x|) : |x⁻¹|≤4 := by
    have hp : 0< |x| := lt_trans (by norm_num) hx
    rw [abs_inv,inv_eq_one_div,div_le_iff₀ hp]
    linarith only [hx]
  have hNz {x : ℝ} (hx : (1:ℝ)/4< |x|) : x≠0 := abs_pos.mp (lt_trans (by norm_num) hx)
  have hScaleMap (d : ℝ) (hd : |s+d|≤1) : MapsTo (fun x : ℝ => (s+d)*x) I I := by
    intro x hx
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg _) |>.trans (by simpa)
  have hmU₁ := hScaleMap d₁ hs₁.2
  have hmU₂ := hScaleMap d₂ hs₂.2
  have hmG₁ := B.small_even_perturbation_maps_old h₁ ⟨hE.1,hE₁₀⟩
    (h₁J.weaken (le_max_left _ _) le_rfl)
  have hmG₂ := B.small_even_perturbation_maps_old h₂ ⟨hE.1,hE₁₀⟩
    (h₂J.weaken (le_max_left _ _) le_rfl)
  have hmV₁ := hmG₁.comp hmU₁
  have hmV₂ := hmG₂.comp hmU₂
  have hScaleΔ (d e T : ℝ) (hT : |d-e|≤T) :
      FiniteJetBound n ((fun x : ℝ => (s+d)*x)-(fun x => (s+e)*x)) I T := by
    have he : ((fun x : ℝ => (s+d)*x)-(fun x => (s+e)*x))=(fun x => (d-e)*x) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [he]
    exact finiteJet_bound_scaled_id.weaken le_rfl hT
  have hU₁E : FiniteJetBound n (U₁-U₀) I E := by
    simpa only [U₁,U₀,add_zero,sub_zero] using hScaleΔ d₁ 0 E (by simpa using hd₁)
  have hU₂E : FiniteJetBound n (U₂-U₀) I E := by
    simpa only [U₂,U₀,add_zero,sub_zero] using hScaleΔ d₂ 0 E (by simpa using hd₂)
  have hUΔ : FiniteJetBound n (U₂-U₁) I δ := hScaleΔ d₂ d₁ δ hdΔ
  have h₁E := h₁J.weaken (le_max_right _ _) le_rfl
  have h₂E := h₂J.weaken (le_max_right _ _) le_rfl
  have hVNear (H : ℝ → ℝ) (V : ℝ → ℝ)
      (hH : ContDiff ℝ shapeSmoothOrder H) (hV : ContDiff ℝ shapeSmoothOrder V)
      (hm : MapsTo V I I) (hJ : FiniteJetBound (n+1) H I E)
      (hΔ : FiniteJetBound n (V-U₀) I E) :
      FiniteJetBound n (((F+H) ∘ V)-V₀) I (C₁*E) := by
    have hh := (hComp₁ 0 H U₀ V contDiff_const hH hU₀ hV hUmap hm E ⟨hE.1,hE₁⟩ E hE.1
      (zeroJetBound _ _ hE.1) hJ (by simpa using zeroJetBound n I hE.1) hΔ
      (by simpa using hJ) hΔ).1
    simpa only [add_zero,V₀] using hh
  have hV₁E : FiniteJetBound n (V₁-V₀) I (C₁*E) :=
    hVNear h₁.val U₁ hh₁ hU₁ hmU₁ h₁E hU₁E
  have hV₂E : FiniteJetBound n (V₂-V₀) I (C₁*E) :=
    hVNear h₂.val U₂ hh₂ hU₂ hmU₂ h₂E hU₂E
  obtain ⟨hVΔ,hVR⟩ := hComp₁ h₁.val h₂.val U₁ U₂ hh₁ hh₂ hU₁ hU₂ hmU₁ hmU₂
    E ⟨hE.1,hE₁⟩ δ hδ h₁E h₂E hU₁E hU₂E hΔJ hUΔ
  have hE' : C₁*E∈Icc (0:ℝ) 1 := ⟨mul_nonneg hC₁0 hE.1,hEC⟩
  have hδ' : 0≤C₁*δ := mul_nonneg hC₁0 hδ
  have h₁E' := h₁E.weaken le_rfl hEE
  have h₂E' := h₂E.weaken le_rfl hEE
  obtain ⟨hWΔ,hWR⟩ := hComp₂ h₁.val h₂.val V₁ V₂ hh₁ hh₂ hV₁ hV₂ hmV₁ hmV₂
    (C₁*E) hE' (C₁*δ) hδ' h₁E' h₂E' hV₁E hV₂E (hΔJ.weaken le_rfl hδδ) hVΔ
  have hWNear : FiniteJetBound n (W₁-W₀) I ((C₂*C₁)*E) := by
    have hh := (hComp₂ 0 h₁.val V₀ V₁ contDiff_const hh₁ hV₀ hV₁ hVmap hmV₁ (C₁*E) hE'
      (C₁*E) hE'.1 (zeroJetBound _ _ hE'.1) h₁E' (by change FiniteJetBound n (V₀-V₀) I _; rw [sub_self]; exact zeroJetBound _ _ hE'.1)
      hV₁E (by simpa using h₁E') hV₁E).1
    simpa only [W₁,W₀,add_zero,mul_assoc] using hh
  let V' := fun x => h (U₀ x)+deriv F (U₀ x)*((d₂-d₁)*x)
  let W' := fun x => h (V₀ x)+deriv F (V₀ x)*V' x
  have hV' : ContDiff ℝ shapeSmoothOrder V' := (hh.comp hU₀).add
    ((hF'.comp hU₀).mul (contDiff_const.mul contDiff_id))
  have hW' : ContDiff ℝ shapeSmoothOrder W' := (hh.comp hV₀).add ((hF'.comp hV₀).mul hV')
  have hVR' : FiniteJetBound n (V₂-V₁-V') I (C₁*E*δ) := by
    have he : (fun x => (F+h₂.val) (U₂ x)-(F+h₁.val) (U₁ x)-(h₂.val-h₁.val) (U₀ x)-
                  deriv F (U₀ x)*(U₂ x-U₁ x)) = V₂-V₁-V' := by
      funext x
      dsimp [V₂,V₁,V',h,G₂,G₁,U₂,U₁]
      ring
    rwa [he] at hVR
  have hWuse := FiniteJetBound.mul (hF'.comp hV₀) ((hV₂.sub hV₁).sub hV') hP0
    (mul_nonneg (mul_nonneg hC₁0 hE.1) hδ) hSlope hVR'
  have hWR' : ContDiff ℝ shapeSmoothOrder
      (fun x => W₂ x-W₁ x-h (V₀ x)-deriv F (V₀ x)*(V₂ x-V₁ x)) :=
    ((hW₂.sub hW₁).sub (hh.comp hV₀)).sub ((hF'.comp hV₀).mul (hV₂.sub hV₁))
  have hWR'' := FiniteJetBound.add hWR' ((hF'.comp hV₀).mul ((hV₂.sub hV₁).sub hV')) hWR hWuse
  have hR : FiniteJetBound n (fun x => W₂ x-W₁ x-W' x) I (C*E*δ) := by
    have he :
        (fun x => (W₂ x-W₁ x-h (V₀ x)-deriv F (V₀ x)*(V₂ x-V₁ x))+
          deriv F (V₀ x)*(V₂ x-V₁ x-V' x)) = fun x => W₂ x-W₁ x-W' x := by
      funext x
      dsimp only [W']
      ring
    change FiniteJetBound n
      (fun x => (W₂ x-W₁ x-h (V₀ x)-deriv F (V₀ x)*(V₂ x-V₁ x))+
        deriv F (V₀ x)*(V₂ x-V₁ x-V' x)) I _ at hWR''
    rw [he] at hWR''
    exact hWR''.weaken le_rfl (le_of_eq (by dsimp only [C]; ring))
  have hDiff : FiniteJetBound n (W₂-W₁) I ((C₂*C₁)*δ) := by
    simpa only [W₂,W₁,mul_assoc] using hWΔ
  have hOut := finiteJet_normalize_two_input_bound hW₀ hW₁ hW₂ hW'
    (hNz hsLower) (hNz hs₁.1) (hNz hs₂.1) (hInv hsLower) (hInv hs₁.1) (hInv hs₂.1)
    hδ hE.1 hM0 (mul_nonneg hC₂0 hC₁0) hC hd₁ hd₂ hdΔ hBase hWNear hDiff hR
  have he :
      (fun x => W₂ x/(s+d₂)-W₁ x/(s+d₁)-(W' x-(d₂-d₁)*(W₀ x/s))/s) =
      (fun x => normalizedRealReturn (F+h₂.val) x-normalizedRealReturn (F+h₁.val) x-
         normalizedRealReturnTangent F (h₂.val-h₁.val) x) := by
    funext x
    rw [normalizedRealReturnTangent_apply,normalizedRealReturn,normalizedRealReturn]
    change W₂ x/(s+d₂)-W₁ x/(s+d₁)-(W' x-(d₂-d₁)*(W₀ x/s))/s =
      W₂ x/(s+d₂)-W₁ x/(s+d₁)-
        (h (V₀ x)+deriv F (V₀ x)*h (U₀ x)+
          (d₂-d₁)*(deriv F (V₀ x)*deriv F (U₀ x)*x-W₀ x/s))/s
    dsimp only [W',V']
    ring
  change FiniteJetBound n
    (fun x => W₂ x/(s+d₂)-W₁ x/(s+d₁)-(W' x-(d₂-d₁)*(W₀ x/s))/s) I _ at hOut
  rwa [he] at hOut

/-- The actual third-jet two-input defect relative to the exact
fixed-point differential, in terms of the separate fourth-jet
size and fourth-jet separation of the input pair. -/
theorem LanfordBranchSetup.real_return_two_input_weak_jet_estimate
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) :
    ∃ ε>0, ∃ K≥0, ∀ (h₁ h₂ d : oldSmoothEvenDirections) (E : ℝ),
      E∈Icc (0:ℝ) ε → oldDirectionJetNorm 4 h₁≤E → oldDirectionJetNorm 4 h₂≤E →
      d.val=normalizedRealReturn (F+h₂.val)-normalizedRealReturn (F+h₁.val) →
      ‖oldRealJetDense 3 d-B.realJetLinearReturn 3 (oldRealJetDense 3 (h₂-h₁))‖≤
        K*E*oldDirectionJetNorm 4 (h₂-h₁) := by
  obtain ⟨ε,hε,K,hK,hR⟩ := B.real_return_two_input_remainder 3
  refine ⟨ε,hε,K,hK,?_⟩
  intro h₁ h₂ d E hE h₁E h₂E hd
  let w := h₂-h₁
  let δ := oldDirectionJetNorm 4 w
  have hδ : 0≤δ := norm_nonneg _
  have h₁J := (oldDirectionJetNorm_bound 4 h₁).weaken le_rfl h₁E
  have h₂J := (oldDirectionJetNorm_bound 4 h₂).weaken le_rfl h₂E
  have hΔJ := oldDirectionJetNorm_bound 4 w
  have h := hR h₁ h₂ E δ hE hδ h₁J h₂J hΔJ
  let z := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero w
  rw [B.realJetLinearReturn_dense]
  change ‖(oldRealFullJetLinear 3) d-(oldRealFullJetLinear 3) z‖≤K*E*δ
  rw [← (oldRealFullJetLinear 3).map_sub]
  apply (oldRealFullJet_norm_iff 3 (d-z).val (d-z).property.1
    (mul_nonneg (mul_nonneg hK hE.1) hδ)).2
  have he : (d-z).val=(fun x => normalizedRealReturn (F+h₂.val) x -
      normalizedRealReturn (F+h₁.val) x - normalizedRealReturnTangent F (h₂.val-h₁.val) x) := by
    funext x
    change d.val x-(normalizedRealReturnTangent F w.val) x=_
    rw [hd]
    rfl
  rwa [he]

#print axioms LanfordBranchSetup.real_return_two_input_remainder
#print axioms LanfordBranchSetup.real_return_two_input_weak_jet_estimate

end
end FeigenbaumTangency
