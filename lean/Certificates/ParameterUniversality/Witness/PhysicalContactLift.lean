import Witness.UniqueFiniteFlip
import Witness.FirstContactSlope
import Witness.GapTransfer

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- Transfer the sign through the image of a continuous, strictly increasing
amplitude. No derivative of the amplitude or its inverse is needed. -/
theorem RegularFlip.physical_sign {U : ℝ→ℝ→ℝ} {A V M : ℝ→ℝ} {s p e d : ℝ} {J : Set ℝ}
    (h : RegularFlip U (A s) (V s)) (hp : 0<p) (he : 0<e) (hd : 0<d)
    (hJ : J∈𝓝 s) (ha : ContinuousOn A J) (hm : StrictMonoOn A J) (hv : ContinuousAt V s)
    (hmatch : ∀ᶠ r in 𝓝 s, U (A r) (U (A r) (V r))=V r ∧
      M (physicalParameter p e (-(A r)*d))=periodTwoSlope U (A r) (V r))
    {m : ℝ} (hM : HasDerivAt M m (physicalParameter p e (-(A s)*d))) : m<0 := by
  obtain ⟨Y,_,_,_,hu,hD,hpos⟩ := h
  let P := fun t : ℝ => physicalParameter p e (-t*d)
  have hagree : ∀ᶠ r in 𝓝 s, M (P (A r))=periodTwoSlope U (A r) (Y (A r)) := by
    filter_upwards [hmatch,((ha.continuousAt hJ).prodMk hv).tendsto.eventually hu] with r hr hr'
    have hy : Y (A r)=V r := hr' hr.1
    rw [hy]
    exact hr.2
  obtain ⟨l,r,hs,hI,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hJ hagree)
  have hIJ : Icc l r⊆J := fun _ ht => (hsub ht).1
  have hlr := hs.1.trans hs.2
  have hi := Icc_mem_nhds_iff.mp hI
  have hder : HasDerivAt (M ∘ P) (finiteContact U (A s) (V s)) (A s) := by
    apply hD.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (hm (hIJ (left_mem_Icc.mpr hlr)) (hIJ hs) hi.1)
      (hm (hIJ hs) (hIJ (right_mem_Icc.mpr hlr)) hi.2)] with t ht
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc hlr (ha.mono hIJ) ht
    exact (hsub hx).2
  have hP : HasDerivAt P (p*(Real.exp (-(A s)*d/e)*(-1*d/e))) (A s) :=
    ((((hasDerivAt_id (A s)).neg.mul_const d).div_const e).exp.const_mul p)
  rw [hder.unique (hM.comp (A s) hP)] at hpos
  have hneg : p*(Real.exp (-(A s)*d/e)*(-1*d/e))<0 :=
    mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hd) he))
  exact lt_of_not_ge fun hn => hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hn hneg.le)

#print axioms RegularFlip.physical_sign
end
end FeigenbaumTangency.LanfordFlipBox
