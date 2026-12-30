import Witness.LanfordCompactRealSuffix

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology

/-- Compactness upgrades the actual moving-return limit to uniform
value convergence on a whole parameter-space rectangle away from
the critical point. A single endpoint estimate would not control
the residual faces of the flip rectangle. -/
theorem OldParamMovingLimit.uniform_rectangle {I J : Set ℝ}
    {F : ℕ→ℝ→ℝ→ℝ} {G : ℝ→ℝ→ℝ}
    (h : OldParamMovingLimit I F G) (hI : IsCompact I) (hJ : IsCompact J)
    (hOld : J⊆Icc (-1:ℝ) 1) (hAway : ∀ x∈J, x≠0)
    (hC : ContinuousOn (fun z : ℝ×ℝ => G z.1 z.2) (I ×ˢ J)) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈I, ∀ x∈J, |F n s x-G s x|≤ε := by
  intro ε hε
  by_contra hbad
  have hFreq : ∃ᶠ n in atTop, ∃ s∈I, ∃ x∈J, ε < |F n s x-G s x| := by
    exact (Filter.not_eventually.mp hbad).mono (fun _ hn => by push Not at hn; exact hn)
  obtain ⟨ns,hns,hw⟩ := extraction_of_frequently_atTop hFreq
  choose ss hs xx hx hbad using hw
  obtain ⟨z,hz,ks,hks,hT⟩ := (hI.prod hJ).tendsto_subseq
    (show ∀ j, (ss j,xx j)∈I ×ˢ J from fun j=>⟨hs j,hx j⟩)
  have hs0 : Tendsto (ss ∘ ks) atTop (𝓝[I] z.1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_fst.continuousAt.tendsto.comp hT,Filter.Eventually.of_forall (fun j => hs (ks j))⟩
  have hx0 : Tendsto (xx ∘ ks) atTop (𝓝[Icc (-1:ℝ) 1] z.2) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_snd.continuousAt.tendsto.comp hT,
        Filter.Eventually.of_forall (fun j => hOld (hx (ks j)))⟩
  have hF := h z.1 hz.1 z.2 (hOld hz.2) (hAway _ hz.2) (ns ∘ ks) (ss ∘ ks) (xx ∘ ks)
    (hns.tendsto_atTop.comp hks.tendsto_atTop) hs0 hx0
  have hWithin : Tendsto (fun j => (ss (ks j),xx (ks j))) atTop (𝓝[I ×ˢ J] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Filter.Eventually.of_forall (fun j => ⟨hs (ks j),hx (ks j)⟩)⟩
  have hG := (hC z hz).tendsto.comp hWithin
  have hD := (hF.sub hG).abs
  rw [sub_self,abs_zero] at hD
  obtain ⟨j,hj⟩ := (hD.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge hj.le) (hbad (ks j))

#print axioms OldParamMovingLimit.uniform_rectangle
end FeigenbaumTangency
