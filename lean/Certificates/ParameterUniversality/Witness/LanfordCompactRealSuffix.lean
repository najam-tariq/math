import Witness.LanfordStrictRealSuffix
import Witness.LanfordSignedEntrance

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Convergence along arbitrary large return depths and simultaneous
moving family and spatial arguments. The limiting spatial point is nonzero. -/
def OldParamMovingLimit (I : Set ℝ) (Fs : ℕ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ I, ∀ x ∈ Icc (-1:ℝ) 1, x ≠ 0 →
    ∀ (ns : ℕ → ℕ) (ss xs : ℕ → ℝ), Tendsto ns atTop atTop →
      Tendsto ss atTop (𝓝[I] s) → Tendsto xs atTop (𝓝[Icc (-1:ℝ) 1] x) →
        Tendsto (fun j => Fs (ns j) (ss j) (xs j)) atTop (𝓝 (G s x))

theorem oldParamMovingLimit_coeff_of_uniform {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ}
    {H : ℝ → WienerCoeffs} (hC : ContinuousOn H I)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ I, ∀ y ∈ Icc (-1:ℝ) 1,
      |Fs n s y - lanfordRealCoeffMap (H s) y| ≤ ε) :
    OldParamMovingLimit I Fs (fun s => lanfordRealCoeffMap (H s)) := by
  intro s hs x hx _ ns ss xs hns hss hxs
  have hHs := (hC s hs).tendsto.comp hss
  obtain ⟨hxs',hInx⟩ := tendsto_nhdsWithin_iff.mp hxs
  have hIns := (tendsto_nhdsWithin_iff.mp hss).2
  have hd : Tendsto (fun j => Fs (ns j) (ss j) (xs j) - lanfordRealCoeffMap (H s) (xs j))
      atTop (𝓝 (0:ℝ)) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    have hN : ∀ᶠ j in atTop, ‖H (ss j)-H s‖ < ε/2 := by
      have hh := Metric.tendsto_nhds.mp hHs (ε/2) (half_pos hε)
      simpa only [Function.comp_def,dist_eq_norm] using hh
    filter_upwards [hns.eventually (h (ε/2) (half_pos hε)),hIns,hInx,hN] with j hj hsj hxj hNj
    have hDiff : |lanfordRealCoeffMap (H (ss j)) (xs j)-lanfordRealCoeffMap (H s) (xs j)| ≤
        ‖H (ss j)-H s‖ := by
      simpa only [zero_smul,sub_zero,zero_mul,add_zero] using
        (lanford_real_line_error (p:=H s) (q:=H (ss j)) (e:=0) (s:=0)
          (by rw [zero_smul,sub_zero]) (abs_le.mpr hxj))
    rw [Real.dist_eq,sub_zero]
    exact (abs_sub_le _ (lanfordRealCoeffMap (H (ss j)) (xs j)) _).trans_lt
      (by linarith only [hj _ hsj _ hxj,hDiff,hNj])
  have hF := (lanfordRealCoeffMap_analyticAt (H s) (abs_le.mpr hx)).continuousAt.tendsto.comp hxs'
  simpa only [Function.comp_def,zero_add,sub_add_cancel] using hd.add hF

/-- Strict return windows propagate the two-parameter moving limit
through one normalized real return. -/
theorem OldParamMovingLimit.normalizedRealReturn {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} (h : OldParamMovingLimit I Fs G)
    (hW : ∀ s ∈ I, StrictOldReturnWindow (G s)) :
    OldParamMovingLimit I (fun n s => normalizedRealReturn (Fs n s))
      (fun s => normalizedRealReturn (G s)) := by
  intro s hs x hx hx0 ns ss xs hn hss hxs
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hDen := h s hs 1 h1 one_ne_zero ns ss (fun _ => 1) hn hss
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Filter.Eventually.of_forall (fun _ => h1)⟩)
  obtain ⟨hu,hv⟩ := (hW s hs).2 x hx hx0
  have hU : Tendsto (fun j => Fs (ns j) (ss j) 1 * xs j) atTop (𝓝 (G s 1*x)) :=
    hDen.mul (tendsto_nhdsWithin_iff.mp hxs).1
  have hUI : ∀ᶠ j in atTop, Fs (ns j) (ss j) 1 * xs j ∈ Icc (-1:ℝ) 1 :=
    (hU.eventually (Ioo_mem_nhds hu.1 hu.2)).mono (fun _ hj => Ioo_subset_Icc_self hj)
  have hV := h s hs _ (Ioo_subset_Icc_self hu) (mul_ne_zero (hW s hs).1 hx0)
    ns ss _ hn hss (tendsto_nhdsWithin_iff.mpr ⟨hU,hUI⟩)
  have hVI : ∀ᶠ j in atTop, Fs (ns j) (ss j) (Fs (ns j) (ss j) 1 * xs j) ∈ Icc (-1:ℝ) 1 :=
    (hV.eventually (Ioo_mem_nhds hv.1 hv.2)).mono (fun _ hj => ⟨by linarith [hj.1],hj.2.le⟩)
  have hY := h s hs _ ⟨by linarith [hv.1],hv.2.le⟩ hv.1.ne' ns ss _ hn hss
    (tendsto_nhdsWithin_iff.mpr ⟨hV,hVI⟩)
  exact hY.div hDen (hW s hs).1

theorem OldParamMovingLimit.congr_right {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ} {G G' : ℝ → ℝ → ℝ}
    (h : OldParamMovingLimit I Fs G)
    (he : ∀ s ∈ I, EqOn (G s) (G' s) (Icc (-1:ℝ) 1)) : OldParamMovingLimit I Fs G' := by
  intro s hs x hx hx0 ns ss xs hn hss hxs
  rw [←he s hs hx]
  exact h s hs x hx hx0 ns ss xs hn hss hxs

/-- Compactness turns the moving limit into a single depth bound for
the whole parameter interval at the center-test endpoint. -/
theorem OldParamMovingLimit.uniform_endpoint {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : OldParamMovingLimit I Fs G) (hI : IsCompact I)
    (hC : ContinuousOn (fun s => G s 1) I) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ I, |Fs n s 1-G s 1| ≤ ε := by
  intro ε hε
  by_contra hBad
  have hFreq : ∃ᶠ n in atTop, ∃ s ∈ I, ε < |Fs n s 1-G s 1| := by
    exact (Filter.not_eventually.mp hBad).mono (fun _ hn => by push Not at hn; exact hn)
  obtain ⟨ns,hns,hw⟩ := extraction_of_frequently_atTop hFreq
  choose ss hss hb using hw
  obtain ⟨s,hs,ks,hks,hT⟩ := hI.tendsto_subseq hss
  have ht : Tendsto (ss ∘ ks) atTop (𝓝[I] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Filter.Eventually.of_forall (fun j => hss (ks j))⟩
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hF := h s hs 1 h1 one_ne_zero (ns ∘ ks) (ss ∘ ks) (fun _ => 1)
    (hns.tendsto_atTop.comp hks.tendsto_atTop) ht (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Filter.Eventually.of_forall (fun _ => h1)⟩)
  have hG := (hC s hs).tendsto.comp ht
  have hD := (hF.sub hG).abs
  rw [sub_self,abs_zero] at hD
  obtain ⟨j,hj⟩ := (hD.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge hj.le) (hb (ks j))

/-- A strict limiting endpoint sign at every point of a compact
parameter set is eventually shared by the approximating endpoints. -/
theorem OldParamMovingLimit.eventually_neg_endpoint {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} (h : OldParamMovingLimit I Fs G) (hI : IsCompact I)
    (hNeg : ∀ s ∈ I, G s 1 < 0) :
    ∀ᶠ n in atTop, ∀ s ∈ I, Fs n s 1 < 0 := by
  by_contra hBad
  have hFreq : ∃ᶠ n in atTop, ∃ s ∈ I, 0 ≤ Fs n s 1 :=
    (Filter.not_eventually.mp hBad).mono (fun _ hn => by push Not at hn; exact hn)
  obtain ⟨ns,hns,hw⟩ := extraction_of_frequently_atTop hFreq
  choose ss hss hb using hw
  obtain ⟨s,hs,ks,hks,hT⟩ := hI.tendsto_subseq hss
  have ht : Tendsto (ss ∘ ks) atTop (𝓝[I] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Filter.Eventually.of_forall (fun j => hss (ks j))⟩
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hF := h s hs 1 h1 one_ne_zero (ns ∘ ks) (ss ∘ ks) (fun _ => 1)
    (hns.tendsto_atTop.comp hks.tendsto_atTop) ht (tendsto_const_nhdsWithin h1)
  obtain ⟨j,hj⟩ := (hF.eventually (gt_mem_nhds (hNeg s hs))).exists
  exact (not_lt_of_ge (hb (ks j))) hj

#print axioms oldParamMovingLimit_coeff_of_uniform
#print axioms OldParamMovingLimit.normalizedRealReturn
#print axioms OldParamMovingLimit.congr_right
#print axioms OldParamMovingLimit.uniform_endpoint
#print axioms OldParamMovingLimit.eventually_neg_endpoint

end
end FeigenbaumTangency
