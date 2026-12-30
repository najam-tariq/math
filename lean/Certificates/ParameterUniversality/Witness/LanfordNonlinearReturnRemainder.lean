import Witness.LanfordRealPerturbedComposition

namespace FeigenbaumTangency
open Set Function
noncomputable section

private theorem normalized_denominator_remainder {n : ℕ} {I : Set ℝ}
    {f g p : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hp : ContDiff ℝ shapeSmoothOrder p) {s d E M A C : ℝ}
    (hs : s≠0) (hb : s+d≠0) (hs4 : |s⁻¹|≤4) (hb4 : |(s+d)⁻¹|≤4)
    (hd : |d|≤E) (hE : 0≤E) (hM : 0≤M) (hA : 0≤A) (hC : 0≤C)
    (hBase : FiniteJetBound n f I M) (hΔ : FiniteJetBound n (g-f) I (A*E))
    (hR : FiniteJetBound n (fun x => g x-f x-p x) I (C*E^2)) :
    FiniteJetBound n (fun x => g x/(s+d)-f x/s-(p x-d*(f x/s))/s)
      I ((4*C+16*A+64*M)*E^2) := by
  let r₁ := (s+d)⁻¹-s⁻¹
  let r₂ := r₁+d*(s⁻¹)^2
  have hr₁ : r₁= -(d*((s+d)⁻¹*s⁻¹)) := by dsimp [r₁]; field_simp; ring
  have hr₂ : r₂=d^2*((s+d)⁻¹*(s⁻¹)^2) := by dsimp [r₂,r₁]; field_simp; ring
  have hr₁b : |r₁|≤16*E := by
    rw [hr₁,abs_neg,abs_mul,abs_mul]
    calc
      _ ≤ E*(4*4) := mul_le_mul hd (mul_le_mul hb4 hs4 (abs_nonneg _) (by norm_num))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hE
      _ = _ := by ring
  have hr₂b : |r₂|≤64*E^2 := by
    rw [hr₂,abs_mul,abs_mul,abs_pow,abs_pow]
    calc
      _ ≤ E^2*(4*4^2) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2)
        (mul_le_mul hb4 (pow_le_pow_left₀ (abs_nonneg _) hs4 2) (sq_nonneg _) (by norm_num))
        (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have h₀ := (hR.const_mul_real s⁻¹).weaken le_rfl
    (mul_le_mul_of_nonneg_right hs4 (mul_nonneg hC (sq_nonneg E)))
  have h₁ := (hΔ.const_mul_real r₁).weaken le_rfl
    (mul_le_mul_of_nonneg_right hr₁b (mul_nonneg hA hE))
  have h₂ := (hBase.const_mul_real r₂).weaken le_rfl (mul_le_mul_of_nonneg_right hr₂b hM)
  have hs₀ : ContDiff ℝ shapeSmoothOrder (fun x => s⁻¹*(g x-f x-p x)) :=
    contDiff_const.mul ((hg.sub hf).sub hp)
  have hs₁ : ContDiff ℝ shapeSmoothOrder (fun x => r₁*(g-f) x) :=
    contDiff_const.mul (hg.sub hf)
  have hs₂ : ContDiff ℝ shapeSmoothOrder (fun x => r₂*f x) := contDiff_const.mul hf
  have H := FiniteJetBound.add (hs₀.add hs₁) hs₂ (FiniteJetBound.add hs₀ hs₁ h₀ h₁) h₂
  have he : (fun x => s⁻¹*(g x-f x-p x)+r₁*(g-f) x+r₂*f x) =
      (fun x => g x/(s+d)-f x/s-(p x-d*(f x/s))/s) := by
    funext x
    change s⁻¹*(g x-f x-p x)+r₁*(g x-f x)+r₂*f x=_
    dsimp [r₁,r₂]
    field_simp
    ring
  rw [he] at H
  refine H.weaken le_rfl ?_
  change 4*(C*E^2)+(16*E)*(A*E)+(64*E^2)*M ≤ _
  exact le_of_eq (by ring)

/-- Quantitative nonlinear expansion of the actual real normalized return:
an order-(n) quadratic error from order-(n+1) perturbations.
The two extra base derivatives used in composition are certified for the
fixed smooth Lanford branch and are not required of the perturbation bound. -/
theorem LanfordBranchSetup.real_return_quadratic_remainder
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (n : ℕ) :
    ∃ ε>0, ∃ K≥0, ∀ (h : oldSmoothEvenDirections) (E : ℝ), E∈Icc (0:ℝ) ε →
      FiniteJetBound (max 2 (n+1)) h.val (Icc (-1:ℝ) 1) E →
      FiniteJetBound n (fun x => normalizedRealReturn (F+h.val) x -
        normalizedRealReturn F x - normalizedRealReturnTangent F h.val x)
        (Icc (-1:ℝ) 1) (K*E^2) := by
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
  obtain ⟨C₁,hC₁,hComp₁⟩ := exists_finiteJet_perturbed_comp_bound n hF hU₀ hI hI hIc
    B.real_tangent_inner_maps.1
  obtain ⟨C₂,hC₂,hComp₂⟩ := exists_finiteJet_perturbed_comp_bound n hF hV₀ hI hI hIc
    B.real_tangent_inner_maps.2
  obtain ⟨B₀,hB₀,hBase⟩ := exists_finite_jet_bound hW₀ n hI
  obtain ⟨B₁,hB₁,hSlope⟩ := exists_finite_jet_bound (hF'.comp hV₀) n hI
  have hC₁p : 0<C₁ := by linarith only [hC₁]
  have hC₂p : 0<C₂ := by linarith only [hC₂]
  have hB₀p : 0≤B₀ := by linarith only [hB₀]
  have hB₁p : 0≤B₁ := by linarith only [hB₁]
  let C := C₂*C₁^2+(2:ℝ)^n*B₁*C₁
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨min (1/10) C₁⁻¹,lt_min (by norm_num) (inv_pos.mpr hC₁p),
    4*C+16*(C₂*C₁)+64*B₀,by positivity,fun h E hE hj => ?_⟩
  have hE₀ := hE.1
  have hE₁ := hE.2.trans (min_le_left _ _)
  have hE₂ : C₁*E≤1 := by
    simpa only [mul_inv_cancel₀ hC₁p.ne'] using
      mul_le_mul_of_nonneg_left (hE.2.trans (min_le_right _ _)) hC₁p.le
  have hEn : E∈Icc (0:ℝ) 1 := ⟨hE₀,hE₁.trans (by norm_num)⟩
  have hh := h.property.1
  have hG := hF.add hh
  let d := h.val 1
  let G := F+h.val
  let U₁ := fun x : ℝ => (s+d)*x
  let V₁ := G ∘ U₁
  let W₁ := G ∘ V₁
  have hd : |d|≤E := by
    change |h.val 1|≤E
    simpa only [iteratedDeriv_zero] using hj 0 (Nat.zero_le _) 1 (by norm_num)
  have hsp : s= -a := B.branch.right_endpoint
  have hsLower : (1:ℝ)/4 < |s| := by
    rw [hsp,abs_neg,abs_of_pos B.branch.scale_pos]
    linarith only [B.scale_interval.1]
  have hbLower : (1:ℝ)/4 < |s+d| := by
    have hd' := (abs_le.mp hd).2
    have hsign : s+d<0 := by rw [hsp]; linarith only [B.scale_interval.1,hE₁,hd']
    rw [abs_of_neg hsign,hsp]
    linarith only [B.scale_interval.1,hE₁,hd']
  have hbUpper : |s+d|≤1 := by
    have hS : |s|≤(2:ℝ)/5 := by
      rw [hsp,abs_neg,abs_of_pos B.branch.scale_pos]
      exact B.scale_interval.2.le
    exact (abs_add_le _ _).trans (by linarith only [hS,hd,hE₁])
  have hs : s≠0 := abs_pos.mp (lt_trans (by norm_num) hsLower)
  have hb : s+d≠0 := abs_pos.mp (lt_trans (by norm_num) hbLower)
  have hInv {x : ℝ} (hx : (1:ℝ)/4< |x|) : |x⁻¹|≤4 := by
    have hp : 0< |x| := lt_trans (by norm_num) hx
    rw [abs_inv,inv_eq_one_div,div_le_iff₀ hp]
    linarith only [hx]
  have hGm : MapsTo G I I := B.small_even_perturbation_maps_old h ⟨hE₀,hE₁⟩
    (hj.weaken (le_max_left _ _) le_rfl)
  have hU₁ : ContDiff ℝ shapeSmoothOrder U₁ := contDiff_const.mul contDiff_id
  have hU₁m : MapsTo U₁ I I := by
    intro x hx
    apply abs_le.mp
    change |(s+d)*x|≤1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans hbUpper
  have hV₁m : MapsTo V₁ I I := hGm.comp hU₁m
  have hV₁ := hG.comp hU₁
  have hW₁ := hG.comp hV₁
  have hUδ : FiniteJetBound n (U₁-U₀) I E := by
    have he : U₁-U₀=fun x => d*x := by funext x; change (s+d)*x-s*x=_; ring
    rw [he]
    exact finiteJet_bound_scaled_id.weaken le_rfl hd
  have hhj := hj.weaken (le_max_right _ _) le_rfl
  obtain ⟨hVΔ,hVR⟩ := hComp₁ h.val U₁ hh hU₁ hU₁m E hEn hhj hUδ
  obtain ⟨hWΔ,hWR⟩ := hComp₂ h.val V₁ hh hV₁ hV₁m (C₁*E)
    ⟨mul_nonneg hC₁p.le hE₀,hE₂⟩
    (hhj.weaken le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₁ hE₀)) hVΔ
  let V' := fun x => h.val (U₀ x)+deriv F (U₀ x)*(d*x)
  let W' := fun x => h.val (V₀ x)+deriv F (V₀ x)*V' x
  have hV' : ContDiff ℝ shapeSmoothOrder V' :=
    (hh.comp hU₀).add ((hF'.comp hU₀).mul (contDiff_const.mul contDiff_id))
  have hW' : ContDiff ℝ shapeSmoothOrder W' :=
    (hh.comp hV₀).add ((hF'.comp hV₀).mul hV')
  have hVR' : FiniteJetBound n (fun x => V₁ x-V₀ x-V' x) I (C₁*E^2) := by
    have he : (fun x => (F+h.val) (U₁ x)-F (U₀ x)-h.val (U₀ x)-deriv F (U₀ x)*(U₁ x-U₀ x)) =
        fun x => V₁ x-V₀ x-V' x := by
      funext x
      change V₁ x-V₀ x-h.val (U₀ x)-deriv F (U₀ x)*((s+d)*x-s*x) =
        V₁ x-V₀ x-(h.val (U₀ x)+deriv F (U₀ x)*(d*x))
      ring
    rwa [he] at hVR
  have hWuse := FiniteJetBound.mul (hF'.comp hV₀) ((hV₁.sub hV₀).sub hV') hB₁p
    (mul_nonneg hC₁p.le (sq_nonneg _)) hSlope hVR'
  have hWRs : ContDiff ℝ shapeSmoothOrder
      (fun x => W₁ x-W₀ x-h.val (V₀ x)-deriv F (V₀ x)*(V₁ x-V₀ x)) :=
    ((hW₁.sub hW₀).sub (hh.comp hV₀)).sub ((hF'.comp hV₀).mul (hV₁.sub hV₀))
  have hTot := FiniteJetBound.add hWRs ((hF'.comp hV₀).mul ((hV₁.sub hV₀).sub hV')) hWR hWuse
  have hW'R : FiniteJetBound n (fun x => W₁ x-W₀ x-W' x) I (C*E^2) := by
    have he :
        (fun x => (W₁ x-W₀ x-h.val (V₀ x)-deriv F (V₀ x)*(V₁ x-V₀ x))+
          deriv F (V₀ x)*(V₁ x-V₀ x-V' x))=fun x => W₁ x-W₀ x-W' x := by
      funext x
      dsimp only [W']
      ring
    change FiniteJetBound n (fun x => (W₁ x-W₀ x-h.val (V₀ x)-deriv F (V₀ x)*(V₁ x-V₀ x))+
      deriv F (V₀ x)*(V₁ x-V₀ x-V' x)) I _ at hTot
    rw [he] at hTot
    apply hTot.weaken le_rfl
    dsimp [C]
    exact le_of_eq (by ring)
  have hWD : FiniteJetBound n (W₁-W₀) I ((C₂*C₁)*E) := by simpa only [mul_assoc] using hWΔ
  have hOut := normalized_denominator_remainder hW₀ hW₁ hW' hs hb (hInv hsLower) (hInv hbLower)
    hd hE₀ hB₀p (mul_nonneg hC₂p.le hC₁p.le) hC hBase hWD hW'R
  have he : (fun x => W₁ x/(s+d)-W₀ x/s-(W' x-d*(W₀ x/s))/s) =
      fun x => normalizedRealReturn (F+h.val) x-normalizedRealReturn F x-
        normalizedRealReturnTangent F h.val x := by
    funext x
    rw [normalizedRealReturnTangent_apply,normalizedRealReturn,normalizedRealReturn]
    change W₁ x/(s+d)-W₀ x/s-(W' x-d*(W₀ x/s))/s =
      W₁ x/(s+d)-W₀ x/s-
        (h.val (V₀ x)+deriv F (V₀ x)*h.val (U₀ x)+
          d*(deriv F (V₀ x)*deriv F (U₀ x)*x-W₀ x/s))/s
    dsimp only [W',V']
    ring
  change FiniteJetBound n (fun x => W₁ x/(s+d)-W₀ x/s-(W' x-d*(W₀ x/s))/s) I _ at hOut
  rwa [he] at hOut

#print axioms LanfordBranchSetup.real_return_quadratic_remainder
end
end FeigenbaumTangency
