import Mathlib

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology

/-- Uniqueness from strictly positive secants based at every contact.
This does not require global monotonicity or even differentiability. -/
theorem unique_positive_contact {M : ℝ→ℝ} {a b u : ℝ}
    (hcont : ContinuousOn M (Icc a b))
    (hpos : ∀ t∈Ioo a b, M t=u → ∀ᶠ y in 𝓝[≠] t, 0<slope M t y)
    {s t : ℝ} (hs : s∈Ioo a b) (ht : t∈Ioo a b)
    (he : M s=u) (he' : M t=u) : s=t := by
  have aux (x y : ℝ) (hx : x∈Ioo a b) (hy : y∈Ioo a b)
      (hfx : M x=u) (hfy : M y=u) (hlt : x<y) : False := by
    have hr : ∀ᶠ w in 𝓝[>] x, 0<slope M x w := (hpos x hx hfx).filter_mono
      (nhdsWithin_mono _ (fun _ hw => ne_of_gt hw))
    obtain ⟨l,hl,heq⟩ := (hr.and (show ∀ᶠ w in 𝓝[>] x, w∈Ioo x y from Ioo_mem_nhdsGT hlt)).exists
    have hgl : u<M l := hfx.symm.trans_lt ((slope_pos_iff_of_le heq.1.le).mp hl)
    let S := Icc l y ∩ M ⁻¹' {u}
    have hC := hcont.mono (Icc_subset_Icc (hx.1.trans heq.1).le hy.2.le)
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨v,hv⟩ := hS.exists_isLeast ⟨y,right_mem_Icc.mpr heq.2.le,hfy⟩
    have hfv : M v=u := hv.1.2
    have hlv : l<v := hv.1.1.1.lt_of_ne (by intro e; rw [e,hfv] at hgl; exact lt_irrefl _ hgl)
    have hvI : v∈Ioo a b := ⟨(hx.1.trans heq.1).trans hlv,hv.1.1.2.trans_lt hy.2⟩
    have hleft : ∀ᶠ w in 𝓝[<] v, 0<slope M v w := (hpos v hvI hfv).filter_mono
      (nhdsWithin_mono _ (fun _ hw => ne_of_lt hw))
    obtain ⟨w,hw,hwin⟩ := (hleft.and
      (show ∀ᶠ w in 𝓝[<] v, w∈Ioo l v from Ioo_mem_nhdsLT hlv)).exists
    rw [slope_comm] at hw
    have hgw := ((slope_pos_iff_of_le hwin.2.le).mp hw).trans_eq hfv
    have sub : Icc l w ⊆ Icc l y := Icc_subset_Icc_right (hwin.2.le.trans hv.1.1.2)
    obtain ⟨q,hq,heq⟩ := intermediate_value_Icc' hwin.1.le (hC.mono sub)
      (show u∈Icc (M w) (M l) from ⟨hgw.le,hgl.le⟩)
    exact hwin.2.not_ge ((hv.2 (show q∈S from ⟨sub hq,heq⟩)).trans hq.2)
  exact le_antisymm (le_of_not_gt (aux t s ht hs he' he)) (le_of_not_gt (aux s t hs ht he he'))

#print axioms unique_positive_contact
end FeigenbaumTangency.LanfordFlipBox
