import Witness.UniformDerivativeTransfer
import Mathlib.Order.Filter.Curry

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- First take the finite-depth limit at a fixed positive parameter
increment, then shrink the increment. The trial-to-time conversion is
only assumed to have positive bounded chords, not a derivative. -/
theorem two_scale_slope {A f : ℝ→ℝ} {F : ℕ→ℝ→ℝ} {T : ℕ→ℝ} {I : Set ℝ}
    {s M L : ℝ} (hL : 0<L) (hI : Convex ℝ I)
    (hA : ContinuousAt A s)
    (hs : ∀ᶠ t in 𝓝[>] s, A t∈I ∧ A s<A t ∧ slope A s t≤L)
    (hT : Tendsto T atTop (𝓝 (A s))) (hTmem : ∀ᶠ j in atTop, T j∈I)
    (hD : ∀ᶠ j in atTop, CurvatureCap (F j) I M)
    (h0 : Tendsto (fun j => F j (T j)) atTop (𝓝 (f s)))
    (h1 : ∀ᶠ t in 𝓝[>] s, Tendsto (fun j => F j (A t)) atTop (𝓝 (f t))) :
    Tendsto (fun w : ℝ×ℕ => slope A s w.1 * deriv (F w.2) (T w.2)-slope f s w.1)
      ((𝓝[>] s).curry atTop) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 := half_pos hε
  have hsmall : ∀ᶠ t in 𝓝[>] s, L*(M*(A t-A s))<ε/2 := by
    have h := ((hA.tendsto.sub_const (A s)).const_mul M).const_mul L
    rw [sub_self,mul_zero,mul_zero] at h
    exact (h.eventually (gt_mem_nhds hε2)).filter_mono nhdsWithin_le_nhds
  rw [eventually_curry_iff]
  filter_upwards [hs,h1,hsmall,self_mem_nhdsWithin] with t ht ht1 hsm hst
  have hpos : 0<slope A s t := (slope_pos_iff_of_le (le_of_lt hst)).mpr ht.2.1
  have hdiff : Tendsto (fun j => A t-T j) atTop (𝓝 (A t-A s)) :=
    tendsto_const_nhds.sub hT
  have hlim : Tendsto (fun j => slope A s t * slope (F j) (T j) (A t)) atTop
      (𝓝 (slope f s t)) := by
    have h := ((ht1.sub h0).div hdiff (sub_pos.mpr ht.2.1).ne').const_mul (slope A s t)
    rw [show slope A s t*((f t-f s)/(A t-A s))=slope f s t by
      rw [slope_def_field,slope_def_field]
      field_simp [(sub_pos.mpr ht.2.1).ne']] at h
    simpa only [slope_def_field] using h
  filter_upwards [hTmem,hD,hT.eventually (gt_mem_nhds ht.2.1),
    ((hdiff.const_mul M).const_mul L).eventually (gt_mem_nhds hsm),
    Metric.tendsto_nhds.mp hlim (ε/2) hε2] with j hj hcap hlt hbound hj'
  have hclose : |slope A s t * deriv (F j) (T j) - slope A s t * slope (F j) (T j) (A t)|<ε/2 := by
    rw [←mul_sub,abs_mul,abs_of_pos hpos,abs_sub_comm]
    exact (mul_le_mul ht.2.2 (hcap.secant hI hj ht.1 hlt) (abs_nonneg _) hL.le).trans_lt hbound
  rw [Real.dist_eq] at hj'
  rw [Real.dist_eq,sub_zero]
  exact (abs_sub_le _ (slope A s t * slope (F j) (T j) (A t)) _).trans_lt
    ((add_lt_add hclose hj').trans_eq (add_halves ε))

#print axioms two_scale_slope
end
end FeigenbaumTangency.LanfordFlipBox
