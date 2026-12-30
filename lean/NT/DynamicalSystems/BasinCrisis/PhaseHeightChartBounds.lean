import NT.DynamicalSystems.BasinCrisis.NewtonRealScaleJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace BasinCrisis

open Function Set
noncomputable section

/-- Coordinates from normalized phase and height to the flattened
physical sheet chart. The expanding coordinate and parameters
are unchanged. -/
def phaseHeightPack (φ : ℝ ≃ₜ ℝ) (H u : ℝ→ℝ) (p : PhysicalSheetInput) :
    PhysicalSheetInput :=
  (((φ p.1.1.1,H p.1.1.1+Real.exp (u p.1.1.1)*p.1.1.2),p.1.2),p.2)

def phaseHeightUnpack (φ : ℝ ≃ₜ ℝ) (H u : ℝ→ℝ) (p : PhysicalSheetInput) :
    PhysicalSheetInput :=
  let θ := φ.symm p.1.1.1
  (((θ,Real.exp (-u θ)*(p.1.1.2-H θ)),p.1.2),p.2)

theorem phaseHeightUnpack_height (φ : ℝ ≃ₜ ℝ) (H u : ℝ→ℝ) (p : PhysicalSheetInput) :
    (phaseHeightUnpack φ H u p).1.1.2 =
      physicalNormalizedHeight φ H (fun θ => Real.exp (u θ)) p := by
  simp [phaseHeightUnpack,physicalNormalizedHeight,Real.exp_neg,div_eq_mul_inv,mul_comm]

theorem phaseHeightPack_contDiff {φ : ℝ ≃ₜ ℝ} {H u : ℝ→ℝ} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n (φ:ℝ→ℝ)) (hH : ContDiff ℝ n H) (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (phaseHeightPack φ H u) := by
  unfold phaseHeightPack
  fun_prop

theorem phaseHeightUnpack_contDiff {φ : ℝ ≃ₜ ℝ} {H u : ℝ→ℝ} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n (φ.symm:ℝ→ℝ)) (hH : ContDiff ℝ n H) (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (phaseHeightUnpack φ H u) := by
  unfold phaseHeightUnpack
  fun_prop

def phaseHeightHomeomorph (φ : ℝ ≃ₜ ℝ) (H u : ℝ→ℝ)
    (hH : Continuous H) (hu : Continuous u) : PhysicalSheetInput ≃ₜ PhysicalSheetInput where
  toFun := phaseHeightPack φ H u
  invFun := phaseHeightUnpack φ H u
  left_inv := by
    rintro ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
    unfold phaseHeightUnpack phaseHeightPack
    dsimp only
    rw [φ.symm_apply_apply,add_sub_cancel_left,← mul_assoc,← Real.exp_add,neg_add_cancel,
      Real.exp_zero,one_mul]
  right_inv := by
    rintro ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
    unfold phaseHeightUnpack phaseHeightPack
    dsimp only
    rw [φ.apply_symm_apply,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,add_sub_cancel]
  continuous_toFun := by
    unfold phaseHeightPack
    have hφ := φ.continuous
    fun_prop
  continuous_invFun := by
    unfold phaseHeightUnpack
    have hφ := φ.symm.continuous
    fun_prop

theorem phaseHeightPack_deck {φ : ℝ ≃ₜ ℝ} {H u : ℝ→ℝ} (hφ : ∀ θ, φ (θ+1)=φ θ+1)
    (hH : ∀ θ, H (θ+1)=H θ) (hu : ∀ θ, u (θ+1)=u θ) (p : PhysicalSheetInput) :
    phaseHeightPack φ H u (p+(physicalSheetPhaseDeck,0)) =
      phaseHeightPack φ H u p+(physicalSheetPhaseDeck,0) := by
  rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
  simp only [physicalSheetPhaseDeck,Prod.mk_add_mk,phaseHeightPack,add_zero,hφ,hH,hu]

private theorem phase_identity_positive_jet {i : ℕ} (h : 1 ≤ i) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (id:ℝ→ℝ) x‖ ≤ 1 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (id:ℝ→ℝ) =
      fun _ => ContinuousLinearMap.id ℝ ℝ from funext fun _ => fderiv_id]
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ i =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      norm_num

theorem phase_inverse_positive_jet3 (φ : ℝ ≃ₜ ℝ) {d : ℝ}
    (hδ : d ≤ 1/2)
    (hc : ContDiff ℝ 3 ((φ.symm:ℝ→ℝ)-id))
    (hJ : UniformChartJets ((φ.symm:ℝ→ℝ)-id) 3 (64*d)) :
    UniformChartPositiveJets (φ.symm:ℝ→ℝ) 3 33 := by
  intro x j hj hj₁
  have e : (φ.symm:ℝ→ℝ) = id+((φ.symm:ℝ→ℝ)-id) := by abel
  rw [e,iteratedFDeriv_add contDiff_id (hc.of_le (by exact_mod_cast hj₁)),Pi.add_apply]
  exact ((norm_add_le _ _).trans (add_le_add (phase_identity_positive_jet hj x) (hJ x j hj₁))).trans
    (by linarith)

private theorem chart_jet3_comp {f g : ℝ→ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (ha : UniformChartJets f 3 A) (hb : UniformChartPositiveJets g 3 B) :
    UniformChartJets (f∘g) 3 (6*A*B^3) := by
  intro x j hj
  have hh := norm_iteratedFDeriv_comp_le hf hg
    (show (j:WithTop ℕ∞) ≤ 3 by exact_mod_cast hj) x
    (fun i hi => ha (g x) i (hi.trans hj))
    (fun i hi₁ hi =>
      (hb x i hi₁ (hi.trans hj)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi₁))
  have hfac : (j.factorial:ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ 6)
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hA) (pow_le_pow_right₀ hB hj)
    (by positivity) (by positivity))

private def phaseHeightPhaseCLM : PhysicalSheetInput→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).comp (ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ))

private def phaseHeightHeightCLM : PhysicalSheetInput→L[ℝ]ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)).comp (ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ))

private theorem phaseHeightPhaseCLM_norm : ‖phaseHeightPhaseCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  change ‖p.1.1.1‖ ≤ 1*‖p‖
  rw [one_mul]
  exact (norm_fst_le _).trans ((norm_fst_le _).trans (norm_fst_le _))

private theorem phaseHeightHeightCLM_norm : ‖phaseHeightHeightCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  change ‖p.1.1.2‖ ≤ 1*‖p‖
  rw [one_mul]
  exact (norm_snd_le _).trans ((norm_fst_le _).trans (norm_fst_le _))

private theorem physical_cubic_precomp {f : ℝ→ℝ} {A : ℝ}
    (hf : ContDiff ℝ 3 f) (hA : UniformChartJets f 3 A) :
    UniformChartJets (fun p : PhysicalSheetInput => f p.1.1.1) 3 A := by
  let Q := phaseHeightPhaseCLM
  intro p j hj
  change ‖iteratedFDeriv ℝ j (f∘Q) p‖ ≤ _
  rw [Q.iteratedFDeriv_comp_right hf p (show (j:WithTop ℕ∞) ≤ 3 by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) phaseHeightPhaseCLM_norm)).trans
    (hA (Q p) j hj)

private theorem physical_height_projection_jets (p : PhysicalSheetInput) {M : ℝ} (hM : |p.1.1.2| ≤ M) :
    ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun q : PhysicalSheetInput => q.1.1.2) p‖ ≤ 1+M := by
  intro j hj
  let H := phaseHeightHeightCLM
  change ‖iteratedFDeriv ℝ j H p‖ ≤ _
  have hm : 0 ≤ M := (abs_nonneg _).trans hM
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact hM.trans (by linarith)
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ H = fun _ => H from funext fun _ => H.fderiv]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero]; exact phaseHeightHeightCLM_norm.trans (by linarith)
    | succ j =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
      linarith

private theorem physical_scalar_mul_jets_at {f g : PhysicalSheetInput→ℝ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (p : PhysicalSheetInput) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f p‖ ≤ A)
    (hb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i g p‖ ≤ B) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (f*g) p‖ ≤ 8*A*B := by
  have h := norm_iteratedFDeriv_smul_le (𝕜':=ℝ) hf hg p
    (show (j:WithTop ℕ∞) ≤ 3 by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (f*g) p‖ ≤ _ at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*(A*B) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i (by omega)) (hb (j-i) (by omega))
        (norm_nonneg _) hA) (by positivity)
    _ = A*B*2^j := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    _ ≤ A*B*8 := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj).trans_eq (by norm_num)) (mul_nonneg hA hB)
    _ = 8*A*B := by ring

private theorem physical_phase_height_pair_jet_at {f g : PhysicalSheetInput→ℝ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (p : PhysicalSheetInput) (j : ℕ) (hj : j ≤ 3)
    {A B : ℝ} (hA : ‖iteratedFDeriv ℝ j f p‖ ≤ A) (hB : ‖iteratedFDeriv ℝ j g p‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun q : PhysicalSheetInput => (((f q,g q),(0:ℝ×ℝ)),(0:ℝ))) p‖ ≤ max A B := by
  have ha : ContDiff ℝ 3 (fun q => (f q,g q)) := hf.prodMk hg
  have hb : ContDiff ℝ 3 (fun q => ((f q,g q),(0:ℝ×ℝ))) := ha.prodMk contDiff_const
  have hN : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  rw [iteratedFDeriv_prodMk hb.contDiffAt contDiffAt_const hN,
    iteratedFDeriv_prodMk ha.contDiffAt contDiffAt_const hN,
    iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt hN]
  simp only [ContinuousMultilinearMap.opNorm_prod,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,
    max_eq_left (show 0 ≤ max ‖iteratedFDeriv ℝ j f p‖ ‖iteratedFDeriv ℝ j g p‖ from by positivity)]
  exact max_le_max hA hB

/-- Forward and inverse phase-height coordinate changes are
quantitatively close to identity through order three on each
bounded height band. All five physical variables are included in
the derivatives. -/
theorem phaseHeight_coordinate_jet_bounds (φ : ℝ ≃ₜ ℝ) (H u : ℝ→ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1/2)
    (hφ : ContDiff ℝ 3 ((φ:ℝ→ℝ)-id)) (hDφ : UniformChartJets ((φ:ℝ→ℝ)-id) 3 d)
    (hH : ContDiff ℝ 3 H) (hh : UniformChartJets H 3 d) (hu : ContDiff ℝ 3 u)
    (hPlus : UniformChartJets (fun t => Real.exp (u t)-1) 3 (2*d))
    (hMinus : UniformChartJets (fun t => Real.exp (-u t)-1) 3 (2*d)) :
    ContDiff ℝ 3 (phaseHeightPack φ H u) ∧ ContDiff ℝ 3 (phaseHeightUnpack φ H u) ∧
    let Q : ℝ := 6*33^3
    ∀ p : PhysicalSheetInput, ∀ M ≥ 0, |p.1.1.2| ≤ M → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (phaseHeightPack φ H u-id) p‖ ≤ 17*d*(1+M) ∧
      ‖iteratedFDeriv ℝ j (phaseHeightUnpack φ H u-id) p‖ ≤
        (64+16*Q*(1+M)+Q+8*Q^2)*d := by
  let Q : ℝ := 6*33^3
  have hQ : 0 ≤ Q := by norm_num [Q]
  have hr : (φ.symm:ℝ→ℝ)=id+((φ.symm:ℝ→ℝ)-id) := by abel
  have hφ' : ContDiff ℝ 3 (φ:ℝ→ℝ) := by
    rw [show (φ:ℝ→ℝ)=id+((φ:ℝ→ℝ)-id) by abel]
    exact contDiff_id.add hφ
  obtain ⟨hr₀,hrB⟩ := inverse_phase_displacement_jets φ hd hd₁ hφ hDφ
  have hr' : ContDiff ℝ 3 (φ.symm:ℝ→ℝ) := by
    rw [hr]
    exact contDiff_id.add hr₀
  have hrJ := phase_inverse_positive_jet3 φ hd₁ hr₀ hrB
  have hP : ContDiff ℝ 3 (fun t => Real.exp (u t)-1) := hu.exp.sub contDiff_const
  have hN : ContDiff ℝ 3 (fun t => Real.exp (-u t)-1) := hu.neg.exp.sub contDiff_const
  let hp : PhysicalSheetInput→ℝ := fun p => p.1.1.2
  let lift (f : ℝ→ℝ) : PhysicalSheetInput→ℝ := fun p => f p.1.1.1
  let aF := lift ((φ:ℝ→ℝ)-id)
  let hf := lift H
  let sf := lift (fun t => Real.exp (u t)-1)
  let aG := lift ((φ.symm:ℝ→ℝ)-id)
  let hg := lift (H ∘ φ.symm)
  let sg := lift ((fun t => Real.exp (-u t)-1) ∘ φ.symm)
  have cL (f : ℝ→ℝ) (hc : ContDiff ℝ 3 f) : ContDiff ℝ 3 (lift f) :=
    hc.comp phaseHeightPhaseCLM.contDiff
  have hpC : ContDiff ℝ 3 hp := phaseHeightHeightCLM.contDiff
  have hCompH : UniformChartJets (H∘φ.symm) 3 (Q*d) := by
    have h := chart_jet3_comp hd (by norm_num : (1:ℝ)≤33) hH hr' hh hrJ
    convert h using 1 <;> unfold Q <;> ring
  have hCompN : UniformChartJets ((fun t => Real.exp (-u t)-1)∘φ.symm) 3 (2*Q*d) := by
    have h := chart_jet3_comp (show 0 ≤ 2*d by positivity) (by norm_num : (1:ℝ)≤33) hN hr' hMinus hrJ
    convert h using 1 <;> unfold Q <;> ring
  have eF : (phaseHeightPack φ H u-id) =
      fun p => (((aF p,(hf+sf*hp) p),(0,0)),0) := by
    funext p
    change (((φ p.1.1.1-p.1.1.1,H p.1.1.1+Real.exp (u p.1.1.1)*p.1.1.2-p.1.1.2),
      p.1.2-p.1.2),p.2-p.2) =
      ((((φ:ℝ→ℝ) p.1.1.1-p.1.1.1,H p.1.1.1+(Real.exp (u p.1.1.1)-1)*p.1.1.2),(0,0)),0)
    rw [sub_self,sub_self]
    congr 3 <;> ring
  have eG : (phaseHeightUnpack φ H u-id) =
      fun p => (((aG p,(sg*hp-hg-sg*hg) p),(0,0)),0) := by
    funext p
    let t := φ.symm p.1.1.1
    change (((t-p.1.1.1,Real.exp (-u t)*(p.1.1.2-H t)-p.1.1.2),p.1.2-p.1.2),p.2-p.2) =
      (((t-p.1.1.1,(Real.exp (-u t)-1)*p.1.1.2-H t-(Real.exp (-u t)-1)*H t),(0,0)),0)
    rw [sub_self,sub_self]
    congr 3 <;> ring
  refine ⟨phaseHeightPack_contDiff hφ' hH hu,phaseHeightUnpack_contDiff hr' hH hu,
    fun p M hM hpM j hj => ?_⟩
  have ht : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hq := physical_height_projection_jets p hpM
  have haq := physical_cubic_precomp hφ hDφ p j hj
  have hhq := physical_cubic_precomp hH hh p j hj
  have hsfq := physical_cubic_precomp hP hPlus p
  have hsgq := physical_cubic_precomp (hN.comp hr') hCompN p
  have hggq := physical_cubic_precomp (hH.comp hr') hCompH p
  have hnf : ContDiff ℝ 3 hf := cL _ hH
  have hsf : ContDiff ℝ 3 sf := cL _ hP
  have hsg : ContDiff ℝ 3 sg := cL _ (hN.comp hr')
  have hgg : ContDiff ℝ 3 hg := cL _ (hH.comp hr')
  have hp₀ : 0 ≤ 1+M := by linarith
  have hbf := physical_scalar_mul_jets_at hsf hpC p (show 0 ≤ 2*d by positivity) hp₀ hsfq hq j hj
  have hbg := physical_scalar_mul_jets_at hsg hpC p (show 0 ≤ 2*Q*d by positivity) hp₀ hsgq hq j hj
  have hbc := physical_scalar_mul_jets_at hsg hgg p (show 0 ≤ 2*Q*d by positivity)
    (show 0 ≤ Q*d by positivity) hsgq hggq j hj
  have hFP : ContDiff ℝ 3 (sf*hp) := hsf.mul hpC
  have hGP : ContDiff ℝ 3 (sg*hp) := hsg.mul hpC
  have hGC : ContDiff ℝ 3 (sg*hg) := hsg.mul hgg
  have hGS : ContDiff ℝ 3 (sg*hp-hg) := hGP.sub hgg
  have hF : ‖iteratedFDeriv ℝ j (hf+sf*hp) p‖ ≤ d+8*(2*d)*(1+M) := by
    rw [iteratedFDeriv_add (hnf.of_le ht) (hFP.of_le ht),Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add hhq hbf)
  have hG : ‖iteratedFDeriv ℝ j (sg*hp-hg-sg*hg) p‖ ≤
      8*(2*Q*d)*(1+M)+Q*d+8*(2*Q*d)*(Q*d) := by
    rw [iteratedFDeriv_sub (hGS.of_le ht) (hGC.of_le ht),
      iteratedFDeriv_sub (hGP.of_le ht) (hgg.of_le ht),Pi.sub_apply,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hbg (hggq j hj))) hbc)
  constructor
  · rw [eF]
    apply (physical_phase_height_pair_jet_at (cL _ hφ) (hnf.add hFP) p j hj haq hF).trans
    apply max_le
    · nlinarith [mul_nonneg hd hM]
    · nlinarith [mul_nonneg hd hM]
  · rw [eG]
    have ha := physical_cubic_precomp hr₀ hrB p j hj
    apply (physical_phase_height_pair_jet_at (cL _ hr₀) (hGS.sub hGC)
      p j hj ha hG).trans
    have hQd := mul_nonneg hQ hd
    have hQM := mul_nonneg hQd hM
    have hQ2d := mul_nonneg (sq_nonneg Q) hd
    have hsq := mul_le_mul_of_nonneg_right hd₁ (mul_nonneg hQ2d (by norm_num : (0:ℝ)≤16))
    apply max_le <;> nlinarith only [hd,hQd,hQM,hQ2d,hsq]

#print axioms phaseHeightPack_deck
#print axioms phaseHeight_coordinate_jet_bounds

end
end BasinCrisis
