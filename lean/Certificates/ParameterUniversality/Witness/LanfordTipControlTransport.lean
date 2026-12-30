import Witness.LanfordRawFourExclusion
import Witness.LanfordCompactRealSuffix

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

theorem StrictOldReturnWindow.to_tipStepWindow {F : ℝ → ℝ}
    (h : StrictOldReturnWindow F) (hNeg : F 1<0) : OldTipStepWindow F := by
  obtain ⟨hu,hv⟩ := h.2 1 (by norm_num) one_ne_zero
  rw [mul_one] at hu hv
  exact ⟨⟨hu.1,hNeg⟩,hv.1⟩

/-- Strict step windows of the reference maps survive uniformly on a
compact parameter set. Only moving-value convergence is needed. -/
theorem OldParamMovingLimit.eventually_tipStepWindow {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} (h : OldParamMovingLimit I Fs G) (hI : IsCompact I)
    (hW : ∀ s ∈ I, OldTipStepWindow (G s)) :
    ∀ᶠ n in atTop, ∀ s ∈ I, OldTipStepWindow (Fs n s) := by
  by_contra hBad
  have hFreq : ∃ᶠ n in atTop, ∃ s ∈ I, ¬ OldTipStepWindow (Fs n s) :=
    (Filter.not_eventually.mp hBad).mono (fun _ hn => by push Not at hn; exact hn)
  obtain ⟨ns,hns,hw⟩ := extraction_of_frequently_atTop hFreq
  choose ss hss hb using hw
  obtain ⟨s,hs,ks,hks,hT⟩ := hI.tendsto_subseq hss
  have ht : Tendsto (ss ∘ ks) atTop (𝓝[I] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Filter.Eventually.of_forall (fun j => hss (ks j))⟩
  have hn := hns.tendsto_atTop.comp hks.tendsto_atTop
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hDen := h s hs 1 h1 one_ne_zero (ns ∘ ks) (ss ∘ ks) (fun _ => 1)
    hn ht (tendsto_const_nhdsWithin h1)
  have hGw := (hW s hs).1
  have hD := hDen.eventually (Ioo_mem_nhds hGw.1 hGw.2)
  have hArg : Tendsto (fun j => Fs (ns (ks j)) (ss (ks j)) 1) atTop (𝓝[Icc (-1:ℝ) 1] (G s 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hDen,hD.mono (fun j hj => ⟨hj.1.le,hj.2.le.trans zero_le_one⟩)⟩
  have hVal := h s hs _ ⟨hGw.1.le,hGw.2.le.trans zero_le_one⟩ hGw.2.ne (ns ∘ ks) (ss ∘ ks)
    _ hn ht hArg
  have hV := hVal.eventually (lt_mem_nhds (hW s hs).2)
  obtain ⟨j,hj,hj'⟩ := (hD.and hV).exists
  exact hb (ks j) ⟨hj,hj'⟩

/-- Along a fixed finite suffix it suffices to have the
moving comparison to reference maps at each nonterminal step. -/
theorem oldTipControl_iterate_of_moving_limits
    {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ → ℝ}
    {k : ℕ} {L M : ℝ} (hI : IsCompact I)
    (hLocal : ∀ᶠ n : ℕ in atTop, ∀ s ∈ I, OldTipControl (Fs n s) L M)
    (hLim : ∀ j<k, OldParamMovingLimit I (fun n s => (normalizedRealReturn^[j]) (Fs n s)) (G j))
    (hW : ∀ j<k, ∀ s ∈ I, OldTipStepWindow (G j s)) :
    ∃ L' M' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s ∈ I,
      OldTipControl ((normalizedRealReturn^[k]) (Fs n s)) L' M' := by
  induction k with
  | zero => exact ⟨L,M,by simpa only [iterate_zero_apply] using hLocal⟩
  | succ k ih =>
    obtain ⟨L',M',hControl⟩ := ih (fun j hj => hLim j (hj.trans_le (Nat.le_succ k)))
      (fun j hj => hW j (hj.trans_le (Nat.le_succ k)))
    refine ⟨L'^2,L'*M',?_⟩
    filter_upwards [hControl,(hLim k (Nat.lt_succ_self k)).eventually_tipStepWindow hI
      (hW k (Nat.lt_succ_self k))] with n hn hWin s hs
    simpa only [iterate_succ_apply'] using (hn s hs).normalizedRealReturn (hWin s hs)

/-- The old-interval tip and slope estimates are uniform over all
sufficiently small even perturbations of this branch. -/
theorem LanfordBranchSetup.small_even_perturbation_tip_control
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : oldSmoothEvenDirections,
      oldDirectionJetNorm 4 w ≤ (1:ℝ)/10 → OldTipControl (F+w.val) D D := by
  let I := lanfordOldInterval
  obtain ⟨C,hC,hFn⟩ := exists_finite_jet_bound B.branch.smoothF 2 (show IsCompact I from isCompact_Icc)
  let D := C+1/10
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hC]
  refine ⟨D,hD,fun w hw => ?_⟩
  let G := F+w.val
  have hG := B.branch.smoothF.add w.property.1
  have hGF : Differentiable ℝ G := hG.differentiable (by simp [shapeSmoothOrder])
  have hwF := w.property.1.differentiable (by simp [shapeSmoothOrder])
  have hdw := (contDiff_infty_iff_deriv.mp w.property.1).2.differentiable (by simp)
  have hdF := (contDiff_infty_iff_deriv.mp B.branch.smoothF).2.differentiable (by simp)
  have hdG : Differentiable ℝ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2.differentiable (by simp)
  have hG1 : deriv G=fun x => deriv F x+deriv w.val x :=
    funext (fun x => deriv_fun_add (B.branch.smoothF.differentiable (by simp [shapeSmoothOrder]) x) (hwF x))
  have hG2 (x : ℝ) : deriv (deriv G) x=deriv (deriv F) x+deriv (deriv w.val) x := by
    rw [hG1,deriv_fun_add (hdF x) (hdw x)]
  have hWj (i : ℕ) (hi : i≤4) (x : ℝ) (hx : x∈I) : |iteratedDeriv i w.val x|≤(1:ℝ)/10 :=
    (oldDirectionJetNorm_bound 4 w i hi x hx).trans hw
  have hG1b (x : ℝ) (hx : x∈I) : ‖deriv G x‖≤D := by
    rw [hG1,Real.norm_eq_abs]
    simpa only [iteratedDeriv_one] using (abs_add_le _ _).trans
      (add_le_add (hFn 1 (by norm_num) x hx) (hWj 1 (by norm_num) x hx))
  have h2rw (f : ℝ→ℝ) (x : ℝ) : iteratedDeriv 2 f x=deriv (deriv f) x := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have hG2b (x : ℝ) (hx : x∈I) : ‖deriv (deriv G) x‖≤D := by
    rw [hG2,Real.norm_eq_abs]
    simpa only [h2rw] using (abs_add_le _ _).trans
      (add_le_add (hFn 2 le_rfl x hx) (hWj 2 (by norm_num) x hx))
  have hEven : Function.Even G := fun x => by dsimp only [G,Pi.add_apply]; rw [B.chart.evenF x,w.property.2.1 x]
  have htip : G 0=1 := by dsimp only [G,Pi.add_apply]; rw [B.branch.critical_value,w.property.2.2,add_zero]
  have hI₀ : (0:ℝ)∈I := by norm_num [I,lanfordOldInterval]
  have hGd0 : deriv G 0=0 := by
    have h := even_derivative_odd hEven (0:ℝ)
    rw [neg_zero] at h
    linarith only [h]
  have hGdx (x : ℝ) (hx : x∈I) : ‖deriv G x‖≤D*|x| := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hdG y)
      hG2b (convex_Icc (-1:ℝ) 1) hI₀ hx
    simpa only [hGd0,sub_zero,Real.norm_eq_abs] using hh
  have hL (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) : |G x-G y|≤D*|x-y| := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hGF z)
      hG1b (convex_Icc (-1:ℝ) 1) hy hx
    simpa only [Real.norm_eq_abs] using hh
  have hw0 : deriv w.val 0=0 := by
    have h := even_derivative_odd w.property.2.1 (0:ℝ)
    rw [neg_zero] at h
    linarith only [h]
  refine ⟨htip,fun x _ => hEven x,?_,by linarith only [hD],by linarith only [hD],hL,?_⟩
  · apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hG.continuous.continuousOn hGF.differentiableOn
    intro x hx
    have hx' := interior_subset hx
    have hwt (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : ‖deriv (deriv w.val) y‖≤(1:ℝ)/10 := by
      rw [Real.norm_eq_abs,←h2rw]
      exact hWj 2 (by norm_num) y ⟨by linarith only [hy.1],hy.2⟩
    have hwd := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hdw y)
      hwt (convex_Icc (0:ℝ) 1) (by norm_num : (0:ℝ)∈Icc 0 1) hx'
    have hB : |deriv w.val x|≤(1:ℝ)/10*x := by
      simpa only [hw0,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx'.1] using hwd
    change deriv G x ≤ 0
    rw [hG1]
    linarith only [B.slope x hx', (le_abs_self _).trans hB,hx'.1]
  · intro x hx
    have hx' : |x|∈I := ⟨(by norm_num : (-1:ℝ)≤0).trans (abs_nonneg x),abs_le.mpr hx⟩
    have hA : G x=G |x| := by
      by_cases h : 0≤x
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h),hEven]
    have hDer (y : ℝ) (hy : y∈Icc 0 |x|) : ‖deriv G y‖≤D*|x| := by
      have hy' : y∈I := ⟨by linarith only [hy.1],hy.2.trans hx'.2⟩
      exact (hGdx y hy').trans (mul_le_mul_of_nonneg_left
        (by simpa only [abs_of_nonneg hy.1] using hy.2) (by linarith only [hD]))
    have hQ := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hGF y) hDer
      (convex_Icc (0:ℝ) |x|) (left_mem_Icc.mpr (abs_nonneg x)) (right_mem_Icc.mpr (abs_nonneg x))
    change ‖G |x|-G 0‖ ≤ D*|x| * ‖|x| - 0‖ at hQ
    rw [Real.norm_eq_abs,htip,sub_zero,Real.norm_eq_abs,abs_abs,mul_assoc,←pow_two,sq_abs] at hQ
    change |G x-1|≤D*x^2
    rwa [hA]

#print axioms StrictOldReturnWindow.to_tipStepWindow
#print axioms OldParamMovingLimit.eventually_tipStepWindow
#print axioms oldTipControl_iterate_of_moving_limits
#print axioms LanfordBranchSetup.small_even_perturbation_tip_control

end
end FeigenbaumTangency
