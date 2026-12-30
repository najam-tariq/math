import Witness.RegularFiniteFlip
import Witness.UniquePositiveContact

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

theorem RegularFlip.positive_secants {U : ℝ→ℝ→ℝ} {A X : ℝ→ℝ} {s : ℝ} {I : Set ℝ}
    (h : RegularFlip U (A s) (X s)) (hI : I∈𝓝 s)
    (ha : ContinuousAt A s) (hm : StrictMonoOn A I)
    (hc : ContinuousAt X s) (hfix : ∀ t∈I, U (A t) (U (A t) (X t))=X t) :
    ∀ᶠ t in 𝓝[≠] s, 0<slope (fun y => periodTwoSlope U (A y) (X y)) s t := by
  obtain ⟨Y,hY,_,_,huniq,hd,hpos⟩ := h
  let M := fun t => periodTwoSlope U t (Y t)
  have he : ∀ᶠ t in 𝓝 s, Y (A t)=X t := by
    filter_upwards [hI,(ha.prodMk hc).tendsto.eventually huniq] with t ht hu
    exact hu (hfix t ht)
  have hs := mem_of_mem_nhds hI
  have hne : Tendsto A (𝓝[≠] s) (𝓝[≠] (A s)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ha.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hI,self_mem_nhdsWithin] with t ht hn
    exact fun e => hn (hm.injOn ht hs e)
  have hgood : ∀ᶠ t in 𝓝[≠] s, 0<slope M (A s) (A t) :=
    hne.eventually (hd.tendsto_slope.eventually (lt_mem_nhds hpos))
  filter_upwards [hgood,mem_nhdsWithin_of_mem_nhds hI,mem_nhdsWithin_of_mem_nhds he,
    self_mem_nhdsWithin] with t hgt ht heq hts
  rcases (show t≠s from hts).lt_or_gt with hlt|hlt
  · rw [slope_comm] at hgt ⊢
    have h := (slope_pos_iff_of_le (hm ht hs hlt).le).mp hgt
    unfold M at h
    rw [heq,hY] at h
    exact (slope_pos_iff_of_le hlt.le).mpr h
  · have h := (slope_pos_iff_of_le (hm hs ht hlt).le).mp hgt
    unfold M at h
    rw [heq,hY] at h
    exact (slope_pos_iff_of_le hlt.le).mpr h

#print axioms RegularFlip.positive_secants
end
end FeigenbaumTangency.LanfordFlipBox
