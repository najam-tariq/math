import NT.DynamicalSystems.BasinCrisis.ExplicitSmoothSheetTransform
import NT.DynamicalSystems.BasinCrisis.ExpandingSheetTransform

namespace BasinCrisis

open Set Filter Finset
open scoped Topology BoundedContinuousFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxSynthPendingDepth 20 in
set_option maxHeartbeats 1900000 in
/-- Apply the jet-limit theorem directly to iterated Fréchet
derivatives. -/
theorem sheet_c3_of_fourth_envelope
    {f : ℕ→E→ℝ} {g : E→ℝ} {q M C : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hf : ∀ n, ContDiff ℝ 4 (f n))
    (hB : ∀ n x (i : ℕ), i ≤ 4 → ‖iteratedFDeriv ℝ i (f n) x‖ ≤ M)
    (hStep : ∀ n x, ‖f (n+1) x-f n x‖ ≤ C*q^(8*n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ContDiff ℝ 3 g ∧ ∀ x (i : ℕ), i ≤ 3 → ‖iteratedFDeriv ℝ i g x‖ ≤ M := by
  let J₁ (n : ℕ) := fderiv ℝ (f n)
  let J₂ (n : ℕ) := fderiv ℝ (J₁ n)
  let J₃ (n : ℕ) := fderiv ℝ (J₂ n)
  let J₄ (n : ℕ) := fderiv ℝ (J₃ n)
  have hC₁ (n : ℕ) : ContDiff ℝ 3 (J₁ n) := (hf n).fderiv_right (by norm_num)
  have hC₂ (n : ℕ) : ContDiff ℝ 2 (J₂ n) := (hC₁ n).fderiv_right (by norm_num)
  have hC₃ (n : ℕ) : ContDiff ℝ 1 (J₃ n) := (hC₂ n).fderiv_right (by norm_num)
  have h₂ (n : ℕ) (x : E) : ‖J₂ n x‖ ≤ M := by
    have h := hB n x 2 (by decide)
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h
  have h₃ (n : ℕ) (x : E) : ‖J₃ n x‖ ≤ M := by
    have h := hB n x 3 (by decide)
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h
  have h₄ (n : ℕ) (x : E) : ‖J₄ n x‖ ≤ M := by
    have h := hB n x 4 (by decide)
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one] at h
    exact h
  obtain ⟨hg,ht₁,ht₂,ht₃⟩ := sheet_contDiff_three_limit_geometric hq hq₁ hC hM
    (fun n x => ((hf n).differentiable (by norm_num) x).hasFDerivAt)
    (fun n x => ((hC₁ n).differentiable (by norm_num) x).hasFDerivAt)
    (fun n x => ((hC₂ n).differentiable (by norm_num) x).hasFDerivAt)
    (fun n x => ((hC₃ n).differentiable_one x).hasFDerivAt)
    h₂ h₃ h₄ hStep hlim

  refine ⟨hg,fun x i hi => ?_⟩
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    exact le_of_tendsto (hlim x).norm (Eventually.of_forall fun n => by
      simpa only [norm_iteratedFDeriv_zero] using hB n x 0 (by decide))
  · rw [norm_iteratedFDeriv_one]
    exact le_of_tendsto (ht₁ x).norm (Eventually.of_forall fun n => by
      simpa only [J₁,norm_iteratedFDeriv_one] using hB n x 1 (by decide))
  · rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    exact le_of_tendsto (ht₂ x).norm (Eventually.of_forall fun n => h₂ n x)
  · rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    exact le_of_tendsto (ht₃ x).norm (Eventually.of_forall fun n => h₃ n x)

private theorem horizontal_jet_lipschitz
    {P : E×ℝ→ℝ} {C w : ℝ} (hP : ContDiff ℝ 4 P)
    (hPa : ∀ p : E×ℝ, |p.2| ≤ w → ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j P p‖ ≤ C)
    (z : E) {x y : ℝ} (hx : |x| ≤ w) (hy : |y| ≤ w) : |P (z,x)-P (z,y)| ≤ C*|x-y| := by
  have hd (t : ℝ) : HasDerivAt (fun r => P (z,r)) (fderiv ℝ P (z,t) (0,1)) t :=
    ((hP.differentiable (by norm_num)) (z,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  have hn (t : ℝ) (ht : t ∈ Icc (-w) w) : ‖fderiv ℝ P (z,t) (0,1)‖ ≤ C := by
    have h := hPa (z,t) (abs_le.mpr ht) 1 (by decide)
    rw [norm_iteratedFDeriv_one] at h
    exact ((fderiv ℝ P (z,t)).le_opNorm ((0,1):E×ℝ)).trans
      (by simpa [Prod.norm_def] using h)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-w) w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t).hasDerivWithinAt) hn (abs_le.mp hy) (abs_le.mp hx)

set_option maxHeartbeats 2450000 in
set_option maxRecDepth 5000 in
/-- Smoothness of the invariant sheet on a real center domain,
including passive parameters as extra center coordinates. The
bounded four-jet assumption is on the nonlinear part after
splitting off the exact large horizontal expansion. -/
theorem explicit_invariant_sheet_c3
    {Λ Γ A B₀ B C w τ e : ℝ} (P : E×ℝ→ℝ) (Y : E×ℝ→E)
    (hΛ : 0 < Λ) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hDom : 24*w*(24*B)^4+24*C ≤ Λ*w)
    (hCon : 2*(1+τ*B₀+C) ≤ Λ)
    (hExp : ExpandingSheetBounds (fun x z => Λ*x+P (z,x)) (fun x z => Y (z,x)) Γ A B₀)
    (hB₀ : 0 ≤ B₀) (hΓ : 8*(B₀+1) ≤ Γ) (hA : A ≤ τ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (he : e ≤ w) (hAt : ∀ z, |P (z,0)| ≤ e)
    (hP : ContDiff ℝ 4 P) (hY : ContDiff ℝ 4 Y)
    (hPa : ∀ p : E×ℝ, |p.2| ≤ w → ∀ j : ℕ, j ≤ 4 → ‖iteratedFDeriv ℝ j P p‖ ≤ C)
    (hYa : ∀ p : E×ℝ, |p.2| ≤ w → ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j Y p‖ ≤ B) :
    ∃ g : E→ᵇ ℝ, SmallSheet g 0 w τ ∧ ContDiff ℝ 3 (g:E→ℝ) ∧
      (∀ z, Λ*g z+P (z,g z)=g (Y (z,g z))) ∧
      (∀ z (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (g:E→ℝ) z‖ ≤ w) := by
  let X := fun x z => Λ*x+P (z,x)
  let step := explicitSheetStep Λ P Y
  have hAt' (z : E) : |X 0 z-0-0| ≤ e := by
    simpa only [X,mul_zero,zero_add,sub_zero] using hAt z
  obtain ⟨g,hg,_,hRoot⟩ := hExp.invariant_sheet hB₀ hΓ hA hτ hτ₁ hw he hAt'
  have hFix (z : E) : Λ*g z+P (z,g z)=g (Y (z,g z)) := by
    have h := hRoot z
    change Λ*g z+P (z,g z)-0-g (Y (z,g z))=0 at h
    linarith
  have hFix' : step (g:E→ℝ)=g := (explicitSheetStep_fixed_iff hΛ P Y _).2 hFix
  let f (n : ℕ) : E→ℝ := (step^[n]) 0
  have hNext (n : ℕ) : f (n+1)=step (f n) := Function.iterate_succ_apply' _ _ _
  have hEnv : ∀ i, ContDiff ℝ 4 (f i) ∧ ∀ z (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (f i) z‖ ≤ w := by
    intro i
    induction i with
    | zero =>
      change ContDiff ℝ 4 (0:E→ℝ) ∧ _
      refine ⟨contDiff_const,fun z j hj => ?_⟩
      change ‖iteratedFDeriv ℝ j (fun _ : E => (0:ℝ)) z‖ ≤ w
      by_cases h : j = 0
      · subst j
        simpa only [norm_iteratedFDeriv_zero,norm_zero] using hw.le
      · simpa only [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero] using hw.le
    | succ i ih =>
      rw [hNext]
      exact explicitSheetStep_four_jet_envelope hΛ hw.le hw₁ hB hC hDom P Y _ hP hY ih.1 hPa hYa ih.2
  have hWidth (n : ℕ) (z : E) : |f n z| ≤ w := by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (hEnv n).2 z 0 (by decide)
  have hgW (z : E) : |g z| ≤ w := by simpa only [sub_zero] using hg.1 z
  have hR := (div_le_iff₀ hΛ).2 (show 1+τ*B₀+C ≤ (1/2:ℝ)*Λ by linarith)
  have hDist : ∀ n z, |f n z-g z| ≤ w*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero =>
      intro z
      change |0-g z| ≤ w*(1/2:ℝ)^0
      rw [zero_sub,abs_neg,pow_zero,mul_one]
      exact hgW z
    | succ n ih =>
      intro z
      let u := Y (z,f n z)
      let v := Y (z,g z)
      have hbase : dist u v ≤ B₀*|f n z-g z| := hExp.y_horiz _ _ _
      have h₁ : |f n u-g v| ≤ w*(1/2:ℝ)^n+τ*(B₀*|f n z-g z|) := by
        rw [show f n u-g v=(f n u-g u)+(g u-g v) by ring]
        exact (abs_add_le _ _).trans (add_le_add (ih u)
          ((hg.2 u v).trans (mul_le_mul_of_nonneg_left hbase hτ)))
      have h₂ := horizontal_jet_lipschitz hP hPa z (hWidth n z) (hgW z)
      have h3 : |(f n u-P (z,f n z))-(g v-P (z,g z))| ≤
          (1+τ*B₀+C)*(w*(1/2:ℝ)^n) := by
        rw [show (f n u-P (z,f n z))-(g v-P (z,g z))=(f n u-g v)-(P (z,f n z)-P (z,g z)) by ring]
        have hb₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih z) hB₀) hτ
        have hb₂ := mul_le_mul_of_nonneg_left (ih z) hC
        exact ((abs_sub _ _).trans (add_le_add (h₁.trans (add_le_add le_rfl hb₁)) (h₂.trans hb₂))).trans_eq (by ring)
      rw [hNext,← congrFun hFix' z]
      change |Λ⁻¹*(f n u-P (z,f n z))-Λ⁻¹*(g v-P (z,g z))| ≤ _
      rw [← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hΛ.le)]
      calc
        _ ≤ Λ⁻¹*((1+τ*B₀+C)*(w*(1/2:ℝ)^n)) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hΛ.le)
        _ = ((1+τ*B₀+C)/Λ)*(w*(1/2:ℝ)^n) := by ring
        _ ≤ (1/2)*(w*(1/2:ℝ)^n) := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hLim (z : E) : Tendsto (fun i => f i z) atTop (𝓝 (g z)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun i => hDist i z)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul w)
  have hStep (n : ℕ) (z : E) : ‖f (n+1) z-f n z‖ ≤ ((3/2)*w)*(19/20:ℝ)^(8*n) := by
    have he : f (n+1) z-f n z=(f (n+1) z-g z)-(f n z-g z) := by ring
    rw [Real.norm_eq_abs,he]
    have hh := (abs_sub _ _).trans (add_le_add (hDist (n+1) z) (hDist n z))
    apply hh.trans
    rw [pow_succ, show 8*n=8*n from rfl, pow_mul]
    have ht : (1/2:ℝ)^n ≤ ((19/20:ℝ)^8)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact (le_of_eq (by ring : w*((1/2:ℝ)^n*(1/2))+w*(1/2:ℝ)^n=(3/2*w)*(1/2:ℝ)^n)).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have hg3 := sheet_c3_of_fourth_envelope (by norm_num : (0:ℝ) < 19/20) (by norm_num) hw.le
    (by positivity : 0 ≤ 3/2*w) (fun n => (hEnv n).1) (fun n => (hEnv n).2) hStep hLim
  exact ⟨g,hg,hg3.1,hFix,hg3.2⟩

#print axioms sheet_c3_of_fourth_envelope
#print axioms explicit_invariant_sheet_c3

end
end BasinCrisis
